package pkg

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"sort"
	"strings"
)

// ResolvedDep represents a concrete on-disk dependency directory.
type ResolvedDep struct {
	Name     string
	Version  string
	Source   string
	Dir      string
	LibFile  string
	Rev      string
	Checksum string
	Manifest *Manifest
}

// Sync resolves all dependencies declared in projectRoot/anima.toml (fetching git
// dependencies into .anima/deps/<name> when needed), verifies checksums, and
// writes projectRoot/anima.lock.
func Sync(projectRoot string) ([]ResolvedDep, *Lockfile, error) {
	return SyncWithOptions(projectRoot, SyncOptions{})
}

// Offline implies Locked and never changes the checkout. Update is opt-in.
type SyncOptions struct{ Locked, Offline, Update bool }

func SyncWithOptions(projectRoot string, opts SyncOptions) ([]ResolvedDep, *Lockfile, error) {
	if opts.Offline {
		opts.Locked = true
	}
	if opts.Locked && opts.Update {
		return nil, nil, fmt.Errorf("cannot combine update with locked or offline sync")
	}
	deps, err := resolveDeps(projectRoot, !opts.Offline, opts)
	if err != nil {
		return nil, nil, err
	}
	list := make([]ResolvedDep, 0, len(deps))
	lf := &Lockfile{Version: 1}
	for _, d := range deps {
		list = append(list, d)
		lf.Packages = append(lf.Packages, LockedPackage{
			Name:     d.Name,
			Version:  d.Version,
			Source:   d.Source,
			Rev:      d.Rev,
			Checksum: d.Checksum,
		})
	}
	sort.Slice(list, func(i, j int) bool { return list[i].Name < list[j].Name })
	sort.Slice(lf.Packages, func(i, j int) bool { return lf.Packages[i].Name < lf.Packages[j].Name })
	if opts.Locked {
		return list, lf, nil
	}
	if err := WriteLockfile(filepath.Join(projectRoot, LockFile), lf); err != nil {
		return nil, nil, err
	}
	return list, lf, nil
}

// ResolveDeps resolves direct and transitive dependencies for projectRoot.
// If allowFetch is false, git dependencies must already exist in .anima/deps/<name>.
func ResolveDeps(projectRoot string, allowFetch bool) (map[string]ResolvedDep, error) {
	return resolveDeps(projectRoot, allowFetch, SyncOptions{})
}

func resolveDeps(projectRoot string, allowFetch bool, opts SyncOptions) (map[string]ResolvedDep, error) {
	absRoot, err := filepath.Abs(projectRoot)
	if err != nil {
		return nil, err
	}
	m, err := LoadManifest(filepath.Join(absRoot, ManifestFile))
	if err != nil {
		return nil, err
	}
	existingLock, err := LoadLockfile(filepath.Join(absRoot, LockFile))
	if err != nil && (!os.IsNotExist(err) || opts.Locked) {
		return nil, err
	}
	if opts.Update {
		existingLock = nil
	}
	requireEntry := opts.Locked || (!allowFetch && existingLock != nil)

	resolved := map[string]ResolvedDep{}
	inStack := map[string]bool{}
	if m.Package.Name != "" {
		inStack[m.Package.Name] = true
	}

	var walk func(curRoot string, curManifest *Manifest) error
	walk = func(curRoot string, curManifest *Manifest) error {
		names := make([]string, 0, len(curManifest.Dependencies))
		for name := range curManifest.Dependencies {
			names = append(names, name)
		}
		sort.Strings(names)

		for _, name := range names {
			spec := curManifest.Dependencies[name]
			declaredSource := formatDepSource(spec)
			// Compare and lock local Git sources relative to a single workspace root.
			if spec.Git != "" && !filepath.IsAbs(spec.Git) && !strings.Contains(spec.Git, ":") {
				source, err := filepath.Rel(absRoot, filepath.Join(curRoot, filepath.FromSlash(spec.Git)))
				if err != nil {
					return err
				}
				spec.Git = filepath.ToSlash(source)
			}
			if inStack[name] {
				return fmt.Errorf("circular package dependency involving %q", name)
			}
			if prev, ok := resolved[name]; ok {
				wantSrc := formatDepSource(spec)
				if (spec.Path != "" && !isSameResolvedDir(prev.Dir, curRoot, spec)) || (spec.Path == "" && prev.Source != wantSrc) {
					return fmt.Errorf("conflicting dependency %q: %s vs %s", name, prev.Source, wantSrc)
				}
				continue
			}

			locked, present := existingLock.Find(name)
			if !present && (requireEntry || (!allowFetch && spec.Git != "")) {
				return fmt.Errorf("dependency %q missing from anima.lock; run `anima pkg sync`", name)
			}
			// v1 locks written before root-relative comparison kept the manifest
			// spelling (including ./). Keep the pin and verify its contents.
			if present && locked.Source != formatDepSource(spec) && locked.Source != declaredSource {
				return fmt.Errorf("dependency %q source changed; run `anima pkg update`", name)
			}
			dep, err := resolveOne(absRoot, curRoot, name, spec, locked, allowFetch)
			if err != nil {
				return err
			}
			if present && locked.Checksum != dep.Checksum {
				return fmt.Errorf("dependency %q checksum mismatch: expected %s, got %s", name, locked.Checksum, dep.Checksum)
			}
			if present && (locked.Rev != dep.Rev || locked.Version != dep.Version) {
				return fmt.Errorf("dependency %q does not match locked revision or version", name)
			}
			resolved[name] = dep

			if dep.Manifest != nil && len(dep.Manifest.Dependencies) > 0 {
				inStack[name] = true
				if err := walk(dep.Dir, dep.Manifest); err != nil {
					return err
				}
				delete(inStack, name)
			}
		}
		return nil
	}

	if err := walk(absRoot, m); err != nil {
		return nil, err
	}
	if opts.Locked && len(resolved) != len(existingLock.Packages) {
		return nil, fmt.Errorf("anima.lock contains stale dependencies")
	}
	return resolved, nil
}

// ResolveImport resolves a package-qualified import (such as `import mathlib as m`,
// `import mathlib.vec as v`, or `import myapp.utils as u`) using the nearest
// enclosing anima.toml. Returns handled=false if impPath is a relative file path
// or does not match a declared dependency or current package name.
func ResolveImport(fromFile, impPath string) (resolvedPath string, handled bool, err error) {
	return new(ImportResolver).Resolve(fromFile, impPath)
}

// ImportResolver shares a verified dependency graph within one load. Nested
// imports use the application's lock and cache, not a library's own lockfile.
type ImportResolver struct {
	graph map[string]ResolvedDep
	root  string
}

func (r *ImportResolver) Resolve(fromFile, impPath string) (string, bool, error) {
	if strings.HasPrefix(impPath, ".") || strings.HasPrefix(impPath, "/") || strings.HasSuffix(impPath, ".anm") {
		return "", false, nil
	}
	manifestPath, rootDir, found := FindManifest(filepath.Dir(fromFile))
	if !found {
		return "", false, nil
	}
	m, err := LoadManifest(manifestPath)
	if err != nil {
		return "", true, err
	}

	parts := strings.Split(impPath, ".")
	pkgName := parts[0]
	subParts := parts[1:]

	// 1. Self-package import: `import <pkg_name>.<submod>` -> <rootDir>/src/<submod>.anm or <rootDir>/<submod>.anm
	if m.Package.Name != "" && pkgName == m.Package.Name {
		if len(subParts) == 0 {
			lib := m.LibPath(rootDir)
			if lib == "" {
				return "", true, fmt.Errorf("package %q has no library entrypoint (expected src/lib.anm or lib.anm)", pkgName)
			}
			return lib, true, nil
		}
		p, ok := resolveSubmodule(rootDir, subParts)
		if !ok {
			return "", true, fmt.Errorf("module %q not found in package %q (%s)", impPath, pkgName, rootDir)
		}
		return p, true, nil
	}

	// 2. Declared dependency in anima.toml
	if _, isDep := m.Dependencies[pkgName]; !isDep {
		return "", false, nil
	}
	if r.graph == nil || !r.contains(rootDir) {
		r.root = rootDir
		r.graph, err = ResolveDeps(rootDir, false)
		if err != nil {
			return "", true, err
		}
	}
	dep, ok := r.graph[pkgName]
	if !ok {
		return "", true, fmt.Errorf("dependency %q could not be resolved", pkgName)
	}
	if len(subParts) == 0 {
		if dep.LibFile == "" {
			return "", true, fmt.Errorf("dependency %q at %s has no library file (expected src/lib.anm, lib.anm, or %s.anm)", pkgName, dep.Dir, pkgName)
		}
	}
	p := dep.LibFile
	if len(subParts) > 0 {
		p, ok = resolveSubmodule(dep.Dir, subParts)
	}
	if !ok {
		return "", true, fmt.Errorf("module %q not found in dependency %q (%s)", impPath, pkgName, dep.Dir)
	}
	if !coveredSource(dep.Dir, p) {
		return "", true, fmt.Errorf("module %q is outside dependency checksum coverage", impPath)
	}
	return p, true, nil
}

func (r *ImportResolver) contains(root string) bool {
	if root == r.root {
		return true
	}
	for _, d := range r.graph {
		if root == d.Dir {
			return true
		}
	}
	return false
}

func excludedDir(name string) bool {
	return name == ".git" || name == CacheDirName || name == "build" || name == "node_modules"
}

func within(dir, path string) bool {
	rel, err := filepath.Rel(dir, path)
	return err == nil && filepath.IsLocal(rel)
}

func coveredSource(dir, target string) bool {
	rel, err := filepath.Rel(dir, target)
	if err != nil || !filepath.IsLocal(rel) || !strings.HasSuffix(rel, ".anm") {
		return false
	}
	for _, part := range strings.Split(filepath.ToSlash(rel), "/") {
		if excludedDir(part) {
			return false
		}
	}
	return true
}

// CheckImport also checks relative and self imports inside a dependency.
func (r *ImportResolver) CheckImport(from, target string) error {
	for _, dep := range r.graph {
		if within(dep.Dir, from) {
			for _, dst := range r.graph {
				if coveredSource(dst.Dir, target) {
					return nil
				}
			}
			return fmt.Errorf("import %q is outside dependency checksum coverage", target)
		}
	}
	return nil
}

func resolveSubmodule(pkgDir string, subParts []string) (string, bool) {
	rel := filepath.Join(subParts...) + ".anm"
	for _, cand := range []string{
		filepath.Join(pkgDir, "src", rel),
		filepath.Join(pkgDir, rel),
	} {
		if st, err := os.Stat(cand); err == nil && !st.IsDir() {
			return cand, true
		}
	}
	return "", false
}

func resolveOne(workspaceRoot, declaringRoot, name string, spec DepSpec, locked LockedPackage, allowFetch bool) (ResolvedDep, error) {
	var depDir string
	var rev string
	src := formatDepSource(spec)

	if spec.Path != "" {
		p := spec.Path
		if !filepath.IsAbs(p) {
			p = filepath.Join(declaringRoot, filepath.FromSlash(p))
		}
		absDep, err := filepath.Abs(p)
		if err != nil {
			return ResolvedDep{}, err
		}
		st, err := os.Stat(absDep)
		if err != nil || !st.IsDir() {
			return ResolvedDep{}, fmt.Errorf("dependency %q path %q does not exist or is not a directory", name, absDep)
		}
		depDir = absDep
	} else {
		cacheDir := filepath.Join(workspaceRoot, CacheDirName, "deps", name)
		if locked.Name != "" && !fullRev(locked.Rev) {
			return ResolvedDep{}, fmt.Errorf("dependency %q: invalid locked Git revision", name)
		}
		var err error
		if !filepath.IsAbs(spec.Git) && !strings.Contains(spec.Git, ":") {
			spec.Git = filepath.Join(workspaceRoot, filepath.FromSlash(spec.Git))
		}
		rev, err = ensureGitDep(cacheDir, spec, locked.Rev, allowFetch)
		if err != nil {
			return ResolvedDep{}, fmt.Errorf("dependency %q: %w", name, err)
		}
		depDir = cacheDir
	}

	var depManifest *Manifest
	version := "0.0.0"
	libFile := ""
	depManifestPath := filepath.Join(depDir, ManifestFile)
	if _, err := os.Stat(depManifestPath); err == nil {
		dm, err := LoadManifest(depManifestPath)
		if err != nil {
			return ResolvedDep{}, fmt.Errorf("dependency %q manifest: %w", name, err)
		}
		depManifest = dm
		if dm.Package.Version != "" {
			version = dm.Package.Version
		}
		libFile = dm.LibPath(depDir)
	}
	if libFile == "" {
		for _, cand := range []string{"src/lib.anm", "lib.anm", "src/" + name + ".anm", name + ".anm"} {
			p := filepath.Join(depDir, filepath.FromSlash(cand))
			if st, err := os.Stat(p); err == nil && !st.IsDir() {
				libFile = p
				break
			}
		}
	}

	checksum, err := ComputeDirChecksum(depDir)
	if err != nil {
		return ResolvedDep{}, fmt.Errorf("dependency %q checksum: %w", name, err)
	}

	return ResolvedDep{
		Name:     name,
		Version:  version,
		Source:   src,
		Dir:      depDir,
		LibFile:  libFile,
		Rev:      rev,
		Checksum: checksum,
		Manifest: depManifest,
	}, nil
}

func formatDepSource(spec DepSpec) string {
	if spec.Path != "" {
		return "path:" + filepath.ToSlash(spec.Path)
	}
	s := "git:" + spec.Git
	if spec.Tag != "" {
		s += "#tag=" + spec.Tag
	} else if spec.Branch != "" {
		s += "#branch=" + spec.Branch
	} else if spec.Rev != "" {
		s += "#rev=" + spec.Rev
	}
	return s
}

func isSameResolvedDir(prevDir, declaringRoot string, spec DepSpec) bool {
	if spec.Path == "" {
		return false
	}
	p := spec.Path
	if !filepath.IsAbs(p) {
		p = filepath.Join(declaringRoot, filepath.FromSlash(p))
	}
	absP, err := filepath.Abs(p)
	return err == nil && absP == prevDir
}

func fullRev(rev string) bool {
	_, err := hex.DecodeString(rev)
	return err == nil && (len(rev) == 40 || len(rev) == 64)
}

func ensureGitDep(cacheDir string, spec DepSpec, pin string, allowFetch bool) (string, error) {
	git := func(args ...string) (string, error) {
		cmd := exec.Command("git", append([]string{"-C", cacheDir}, args...)...)
		out, err := cmd.Output()
		if err != nil {
			return "", fmt.Errorf("git %s failed: %w", args[0], err)
		}
		return strings.TrimSpace(string(out)), nil
	}
	if st, err := os.Stat(filepath.Join(cacheDir, ".git")); err != nil || !st.IsDir() {
		if !allowFetch {
			return "", fmt.Errorf("missing git cache (run `anima pkg sync` first)")
		}
		if err := os.MkdirAll(filepath.Dir(cacheDir), 0755); err != nil {
			return "", err
		}
		if err := exec.Command("git", "clone", "-c", "core.autocrlf=false", "--quiet", "--", spec.Git, cacheDir).Run(); err != nil {
			return "", fmt.Errorf("git clone failed: %w", err)
		}
	}
	head, err := git("rev-parse", "HEAD")
	if err != nil {
		return "", err
	}
	if !allowFetch {
		if head != pin {
			return "", fmt.Errorf("cached revision differs from lock; run `anima pkg sync`")
		}
		return head, nil
	}
	// Older caches inherited checkout conversion. Never pin converted bytes
	// that a fresh clone of the same commit cannot reproduce.
	if mode, _ := git("config", "--local", "--get", "core.autocrlf"); mode != "false" {
		eol, err := git("ls-files", "--eol", "--", "*.anm", ManifestFile)
		if err != nil {
			return "", err
		}
		for _, line := range strings.Split(eol, "\n") {
			fields := strings.Fields(line)
			if len(fields) >= 2 && fields[0] == "i/lf" && fields[1] == "w/crlf" && !strings.Contains(line, "eol=crlf") {
				return "", fmt.Errorf("legacy Git cache has converted line endings; move %s aside and run `anima pkg sync`", cacheDir)
			}
		}
	}
	if head == pin {
		return head, nil
	}
	// Never record local edits as a new Git pin or overwrite a dirty checkout.
	dirty, err := git("status", "--porcelain", "--untracked-files=all", "--ignored")
	if err != nil {
		return "", err
	}
	if dirty != "" {
		return "", fmt.Errorf("modified git cache; restore clean dependency before sync")
	}
	target := pin
	if pin == "" {
		ref := "HEAD"
		switch {
		case spec.Branch != "":
			ref = "refs/heads/" + spec.Branch
		case spec.Tag != "":
			ref = "refs/tags/" + spec.Tag
		case spec.Rev != "":
			ref = spec.Rev
		}
		if spec.Rev != "" && len(ref) < 40 && len(ref) >= 4 && strings.Trim(ref, "0123456789abcdefABCDEF") == "" {
			// Git servers do not accept abbreviated object IDs as fetch refspecs.
			if _, err = git("fetch", "--quiet", "--no-tags", "--", spec.Git, "refs/heads/*:refs/anima/heads/*"); err != nil {
				return "", err
			}
			target, err = git("rev-parse", "--verify", ref+"^{commit}")
		} else {
			if _, err = git("fetch", "--quiet", "--no-tags", "--", spec.Git, ref); err != nil {
				return "", err
			}
			target, err = git("rev-parse", "--verify", "FETCH_HEAD^{commit}")
		}
		if err != nil {
			return "", err
		}
	} else if _, err := git("cat-file", "-e", pin+"^{commit}"); err != nil {
		if _, err := git("fetch", "--quiet", "--no-tags", "--", spec.Git, pin); err != nil {
			return "", err
		}
	}
	if _, err := git("-c", "core.autocrlf=false", "checkout", "--quiet", "--detach", target); err != nil {
		return "", err
	}
	return git("rev-parse", "HEAD")
}

// ComputeDirChecksum computes a deterministic sha256 checksum over all .anm files
// and anima.toml inside dir, skipping .git, .anima, and build directories.
func ComputeDirChecksum(dir string) (string, error) {
	var files []string
	dir, err := filepath.EvalSymlinks(dir)
	if err != nil {
		return "", err
	}
	err = filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		name := d.Name()
		if path != dir && excludedDir(name) {
			if d.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if d.IsDir() {
			return nil
		}
		if d.Type()&fs.ModeSymlink != 0 {
			st, err := os.Stat(path)
			if err != nil {
				return err
			}
			if st.IsDir() {
				return fmt.Errorf("cannot checksum nested directory symlink %s", path)
			}
		}
		if strings.HasSuffix(d.Name(), ".anm") || d.Name() == ManifestFile {
			rel, err := filepath.Rel(dir, path)
			if err != nil {
				return err
			}
			files = append(files, filepath.ToSlash(rel))
		}
		return nil
	})
	if err != nil {
		return "", err
	}
	sort.Strings(files)

	h := sha256.New()
	for _, rel := range files {
		data, err := os.ReadFile(filepath.Join(dir, filepath.FromSlash(rel)))
		if err != nil {
			return "", err
		}
		h.Write([]byte(rel))
		h.Write([]byte{0})
		h.Write(data)
		h.Write([]byte{0})
	}
	return "sha256:" + hex.EncodeToString(h.Sum(nil)), nil
}
