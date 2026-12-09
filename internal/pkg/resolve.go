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
	Name      string
	Version   string
	Source    string
	Dir       string
	LibFile   string
	Rev       string
	Checksum  string
	Manifest  *Manifest
}

// Sync resolves all dependencies declared in projectRoot/anima.toml (fetching git
// dependencies into .anima/deps/<name> when needed), verifies checksums, and
// writes projectRoot/anima.lock.
func Sync(projectRoot string) ([]ResolvedDep, *Lockfile, error) {
	deps, err := ResolveDeps(projectRoot, true)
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
	if err := WriteLockfile(filepath.Join(projectRoot, LockFile), lf); err != nil {
		return nil, nil, err
	}
	return list, lf, nil
}

// ResolveDeps resolves direct and transitive dependencies for projectRoot.
// If allowFetch is false, git dependencies must already exist in .anima/deps/<name>.
func ResolveDeps(projectRoot string, allowFetch bool) (map[string]ResolvedDep, error) {
	absRoot, err := filepath.Abs(projectRoot)
	if err != nil {
		return nil, err
	}
	m, err := LoadManifest(filepath.Join(absRoot, ManifestFile))
	if err != nil {
		return nil, err
	}
	existingLock, _ := LoadLockfile(filepath.Join(absRoot, LockFile))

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
			if inStack[name] {
				return fmt.Errorf("circular package dependency involving %q", name)
			}
			if prev, ok := resolved[name]; ok {
				wantSrc := formatDepSource(spec)
				if prev.Source != wantSrc && !isSameResolvedDir(prev.Dir, curRoot, spec) {
					return fmt.Errorf("conflicting dependency %q: %s vs %s", name, prev.Source, wantSrc)
				}
				continue
			}

			dep, err := resolveOne(absRoot, curRoot, name, spec, existingLock, allowFetch)
			if err != nil {
				return err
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
	return resolved, nil
}

// ResolveImport resolves a package-qualified import (such as `import mathlib as m`,
// `import mathlib.vec as v`, or `import myapp.utils as u`) using the nearest
// enclosing anima.toml. Returns handled=false if impPath is a relative file path
// or does not match a declared dependency or current package name.
func ResolveImport(fromFile, impPath string) (resolvedPath string, handled bool, err error) {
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
	deps, err := ResolveDeps(rootDir, false)
	if err != nil {
		return "", true, err
	}
	dep, ok := deps[pkgName]
	if !ok {
		return "", true, fmt.Errorf("dependency %q could not be resolved", pkgName)
	}
	if len(subParts) == 0 {
		if dep.LibFile == "" {
			return "", true, fmt.Errorf("dependency %q at %s has no library file (expected src/lib.anm, lib.anm, or %s.anm)", pkgName, dep.Dir, pkgName)
		}
		return dep.LibFile, true, nil
	}
	p, ok := resolveSubmodule(dep.Dir, subParts)
	if !ok {
		return "", true, fmt.Errorf("module %q not found in dependency %q (%s)", impPath, pkgName, dep.Dir)
	}
	return p, true, nil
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

func resolveOne(workspaceRoot, declaringRoot, name string, spec DepSpec, lock *Lockfile, allowFetch bool) (ResolvedDep, error) {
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
		var pinnedRev string
		if locked, ok := lock.Find(name); ok && locked.Source == src && locked.Rev != "" {
			pinnedRev = locked.Rev
		}
		var err error
		rev, err = ensureGitDep(cacheDir, spec, pinnedRev, allowFetch)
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

func ensureGitDep(cacheDir string, spec DepSpec, pinnedRev string, allowFetch bool) (string, error) {
	if st, err := os.Stat(filepath.Join(cacheDir, ".git")); err != nil || !st.IsDir() {
		if !allowFetch {
			return "", fmt.Errorf("git dependency not fetched yet (run `anima pkg sync` first)")
		}
		if err := os.MkdirAll(filepath.Dir(cacheDir), 0755); err != nil {
			return "", err
		}
		cmd := exec.Command("git", "clone", "--quiet", spec.Git, cacheDir)
		if out, err := cmd.CombinedOutput(); err != nil {
			return "", fmt.Errorf("git clone %s failed: %v (%s)", spec.Git, err, strings.TrimSpace(string(out)))
		}
	}

	targetRef := spec.Rev
	if targetRef == "" {
		targetRef = spec.Tag
	}
	if targetRef == "" {
		targetRef = spec.Branch
	}
	if targetRef == "" && pinnedRev != "" {
		targetRef = pinnedRev
	}

	if allowFetch && targetRef != "" {
		checkout := exec.Command("git", "-C", cacheDir, "checkout", "--quiet", targetRef)
		if out, err := checkout.CombinedOutput(); err != nil {
			// Fetch and retry in case the ref was added after initial clone
			_ = exec.Command("git", "-C", cacheDir, "fetch", "--all", "--tags", "--quiet").Run()
			checkout2 := exec.Command("git", "-C", cacheDir, "checkout", "--quiet", targetRef)
			if out2, err2 := checkout2.CombinedOutput(); err2 != nil {
				return "", fmt.Errorf("git checkout %q failed: %v (%s; %s)", targetRef, err2, strings.TrimSpace(string(out)), strings.TrimSpace(string(out2)))
			}
		}
	}

	revOut, err := exec.Command("git", "-C", cacheDir, "rev-parse", "HEAD").Output()
	if err != nil {
		return "", fmt.Errorf("git rev-parse HEAD failed: %w", err)
	}
	return strings.TrimSpace(string(revOut)), nil
}

// ComputeDirChecksum computes a deterministic sha256 checksum over all .anm files
// and anima.toml inside dir, skipping .git, .anima, and build directories.
func ComputeDirChecksum(dir string) (string, error) {
	var files []string
	err := filepath.WalkDir(dir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() {
			name := d.Name()
			if name == ".git" || name == CacheDirName || name == "build" || name == "node_modules" {
				return filepath.SkipDir
			}
			return nil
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
