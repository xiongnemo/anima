package pkg_test

import (
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/xiongnemo/anima/internal/loader"
	"github.com/xiongnemo/anima/internal/pkg"
	"github.com/xiongnemo/anima/internal/sema"
	"github.com/xiongnemo/anima/internal/verify/spark"
	"github.com/xiongnemo/anima/internal/vm"
)

func TestManifestAndLockfileRoundTrip(t *testing.T) {
	raw := `# Anima project manifest
[package]
name = "demo_app"
version = "0.2.0"
entry = "src/main.anm"
description = "Demo project"

[workspace]
members = ["crates/a", "crates/b"]

[dependencies]
mathlib = { path = "../mathlib" }
netutil = { git = "https://example.com/netutil.git", tag = "v1.0.0" }
`
	m, err := pkg.ParseManifest([]byte(raw))
	if err != nil {
		t.Fatalf("ParseManifest failed: %v", err)
	}
	if m.Package.Name != "demo_app" || m.Package.Version != "0.2.0" || m.Package.Entry != "src/main.anm" {
		t.Fatalf("unexpected package meta: %+v", m.Package)
	}
	if len(m.Workspace.Members) != 2 || m.Workspace.Members[0] != "crates/a" {
		t.Fatalf("unexpected workspace members: %+v", m.Workspace.Members)
	}
	if m.Dependencies["mathlib"].Path != "../mathlib" || m.Dependencies["netutil"].Tag != "v1.0.0" {
		t.Fatalf("unexpected dependencies: %+v", m.Dependencies)
	}

	rendered := pkg.RenderManifest(m)
	m2, err := pkg.ParseManifest([]byte(rendered))
	if err != nil {
		t.Fatalf("re-parse rendered manifest failed: %v\n%s", err, rendered)
	}
	if m2.Package.Name != m.Package.Name || len(m2.Dependencies) != 2 {
		t.Fatalf("round-trip mismatch: %+v", m2)
	}

	lf := &pkg.Lockfile{
		Version: 1,
		Packages: []pkg.LockedPackage{
			{Name: "mathlib", Version: "0.1.0", Source: "path:../mathlib", Checksum: "sha256:abc"},
			{Name: "netutil", Version: "1.0.0", Source: "git:https://example.com/netutil.git#tag=v1.0.0", Rev: "deadbeef", Checksum: "sha256:def"},
		},
	}
	lfRaw := pkg.RenderLockfile(lf)
	lf2, err := pkg.ParseLockfile([]byte(lfRaw))
	if err != nil {
		t.Fatalf("re-parse lockfile failed: %v\n%s", err, lfRaw)
	}
	if len(lf2.Packages) != 2 {
		t.Fatalf("expected 2 locked packages, got %d", len(lf2.Packages))
	}
	if got, ok := lf2.Find("netutil"); !ok || got.Rev != "deadbeef" {
		t.Fatalf("expected netutil rev=deadbeef, got %+v ok=%v", got, ok)
	}
}

func TestPathDependencyImportVerifyAndRun(t *testing.T) {
	ws := t.TempDir()
	libDir := filepath.Join(ws, "mathlib")
	appDir := filepath.Join(ws, "app")

	if err := os.MkdirAll(filepath.Join(libDir, "src"), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(appDir, "src"), 0755); err != nil {
		t.Fatal(err)
	}

	// Library package
	if err := os.WriteFile(filepath.Join(libDir, "anima.toml"), []byte(`[package]
name = "mathlib"
version = "0.3.0"
lib = "src/lib.anm"
`), 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libDir, "src", "lib.anm"), []byte(`##! Bounded math helpers.

## Double a bounded integer.
def double(x: int[0..500]) -> int[0..1000]:
    ensures: result == x + x
    return x + x
`), 0644); err != nil {
		t.Fatal(err)
	}

	// App package depending on mathlib
	if err := os.WriteFile(filepath.Join(appDir, "anima.toml"), []byte(`[package]
name = "app"
version = "0.1.0"
entry = "src/main.anm"

[dependencies]
mathlib = { path = "../mathlib" }
`), 0644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(appDir, "src", "main.anm")
	if err := os.WriteFile(mainPath, []byte(`import mathlib as m

def main() -> int:
    v = m.double(21)
    print(f"ans={v}")
    return 0
`), 0644); err != nil {
		t.Fatal(err)
	}

	// Sync writes anima.lock with checksum
	deps, lf, err := pkg.Sync(appDir)
	if err != nil {
		t.Fatalf("pkg.Sync failed: %v", err)
	}
	if len(deps) != 1 || deps[0].Name != "mathlib" || deps[0].Version != "0.3.0" {
		t.Fatalf("unexpected resolved deps: %+v", deps)
	}
	if len(lf.Packages) != 1 || !strings.HasPrefix(lf.Packages[0].Checksum, "sha256:") {
		t.Fatalf("unexpected lockfile: %+v", lf)
	}

	// Loader resolves `import mathlib as m`, SPARK verifies, VM runs
	if err := os.MkdirAll(filepath.Join(libDir, "build"), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(libDir, "build", "generated.anm"), []byte("# ignored"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := loader.LoadSource(mainPath, "import mathlib.build.generated as gen\n"); err == nil || !strings.Contains(err.Error(), "checksum coverage") {
		t.Fatalf("expected untracked module rejection: %v", err)
	}
	prog, err := loader.Load(mainPath)
	if err != nil {
		t.Fatalf("loader.Load failed: %v", err)
	}
	info, err := sema.Check(prog)
	if err != nil {
		t.Fatalf("sema.Check failed: %v", err)
	}
	sp := spark.Verify(info)
	if !sp.OK() {
		t.Fatalf("SPARK verification failed: %v", sp.Errors())
	}
	rawMain, _ := os.ReadFile(mainPath)
	cp, err := vm.Compile(info, string(rawMain), true)
	if err != nil {
		t.Fatalf("vm.Compile failed: %v", err)
	}
	var out strings.Builder
	m := vm.NewVM(cp, vm.RunOptions{Seed: 1, Stdout: &out})
	if _, err := m.Run(); err != nil {
		t.Fatalf("vm.Run failed: %v", err)
	}
	if strings.TrimSpace(out.String()) != "ans=42" {
		t.Fatalf("expected ans=42, got %q", out.String())
	}
	if err := os.WriteFile(filepath.Join(libDir, "src", "lib.anm"), []byte("# changed\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.Sync(appDir); err == nil || !strings.Contains(err.Error(), "checksum mismatch") {
		t.Fatalf("changed path accepted: %v", err)
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Update: true}); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Offline: true}); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(appDir, "anima.lock"), []byte("not a lock"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := pkg.ResolveDeps(appDir, false); err == nil {
		t.Fatal("ignored invalid lock")
	}

}

func TestGitDependencySyncAndResolve(t *testing.T) {
	if _, err := exec.LookPath("git"); err != nil {
		t.Skip("git not installed")
	}
	ws := t.TempDir()
	remoteDir := filepath.Join(ws, "remote_repo")
	appDir := filepath.Join(ws, "app")
	if err := os.MkdirAll(filepath.Join(remoteDir, "src"), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(appDir, "src"), 0755); err != nil {
		t.Fatal(err)
	}

	// Create a local git repo as our dependency remote
	if err := os.WriteFile(filepath.Join(remoteDir, "anima.toml"), []byte(`[package]
name = "greeter"
version = "1.0.0"
`), 0644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(remoteDir, "src", "lib.anm"), []byte(`def hello(name: str) -> str:
    return f"hello {name}"
`), 0644); err != nil {
		t.Fatal(err)
	}
	runGit := func(args ...string) {
		t.Helper()
		cmd := exec.Command("git", append([]string{"-C", remoteDir}, args...)...)
		cmd.Env = append(os.Environ(),
			"GIT_AUTHOR_NAME=Test",
			"GIT_AUTHOR_EMAIL=test@example.com",
			"GIT_COMMITTER_NAME=Test",
			"GIT_COMMITTER_EMAIL=test@example.com",
		)
		if out, err := cmd.CombinedOutput(); err != nil {
			t.Fatalf("git %v failed: %v\n%s", args, err, out)
		}
	}
	runGit("init", "-q")
	runGit("add", ".")
	runGit("commit", "-q", "-m", "init")
	runGit("tag", "v1.0.0")
	runGit("branch", "stable")

	if err := os.WriteFile(filepath.Join(appDir, "anima.toml"), []byte(`[package]
name = "app"
version = "0.1.0"
entry = "src/main.anm"

[dependencies]
greeter = { git = "`+filepath.ToSlash(remoteDir)+`", tag = "v1.0.0" }
`), 0644); err != nil {
		t.Fatal(err)
	}
	mainPath := filepath.Join(appDir, "src", "main.anm")
	if err := os.WriteFile(mainPath, []byte(`import greeter as g

def main() -> int:
    print(g.hello("world"))
    return 0
`), 0644); err != nil {
		t.Fatal(err)
	}

	deps, lf, err := pkg.Sync(appDir)
	if err != nil {
		t.Fatalf("pkg.Sync git dep failed: %v", err)
	}
	if len(deps) != 1 || deps[0].Rev == "" || len(lf.Packages) != 1 || lf.Packages[0].Rev == "" {
		t.Fatalf("expected pinned git rev, got deps=%+v lf=%+v", deps, lf)
	}

	prog, err := loader.Load(mainPath)
	if err != nil {
		t.Fatalf("loader.Load with git dep failed: %v", err)
	}
	if _, err := sema.Check(prog); err != nil {
		t.Fatalf("sema.Check with git dep failed: %v", err)
	}
	// The same relative URL in a nested manifest must not select the root's repository.
	nested := filepath.Join(appDir, "nested")
	if err := os.Mkdir(nested, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(nested, "anima.toml"), []byte("[package]\nname = \"nested\"\n[dependencies]\ngreeter = { git = \"../remote_repo\", tag = \"v1.0.0\" }\n"), 0644); err != nil {
		t.Fatal(err)
	}
	appManifest := filepath.Join(appDir, "anima.toml")
	original, err := os.ReadFile(appManifest)
	if err != nil {
		t.Fatal(err)
	}
	legacy := strings.Replace(string(original), filepath.ToSlash(remoteDir), "./../remote_repo", 1)
	if err := os.WriteFile(appManifest, []byte(legacy), 0644); err != nil {
		t.Fatal(err)
	}
	lf.Packages[0].Source = "git:./../remote_repo#tag=v1.0.0"
	if err := os.WriteFile(filepath.Join(appDir, "anima.lock"), []byte(pkg.RenderLockfile(lf)), 0644); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Locked: true}); err != nil {
		t.Fatal(err)
	}
	lf.Packages[0].Source = deps[0].Source
	if err := os.WriteFile(filepath.Join(appDir, "anima.lock"), []byte(pkg.RenderLockfile(lf)), 0644); err != nil {
		t.Fatal(err)
	}
	conflict := strings.Replace(string(original), filepath.ToSlash(remoteDir), "../remote_repo", 1) + "nested = { path = \"nested\" }\n"
	if err := os.WriteFile(appManifest, []byte(conflict), 0644); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Update: true}); err == nil || !strings.Contains(err.Error(), "conflicting dependency") {
		t.Fatalf("expected relative git conflict, got %v", err)
	}
	if err := os.WriteFile(appManifest, original, 0644); err != nil {
		t.Fatal(err)
	}
	first := deps[0].Rev
	if err := os.WriteFile(filepath.Join(remoteDir, "src", "lib.anm"), []byte("# v2\n"), 0644); err != nil {
		t.Fatal(err)
	}
	runGit("commit", "-qam", "v2")
	runGit("tag", "-f", "v1.0.0")
	cache := filepath.Join(appDir, ".anima", "deps", "greeter")
	if err := os.Rename(cache, cache+".old"); err != nil {
		t.Fatal(err)
	}
	if err := exec.Command("git", "clone", "-c", "core.autocrlf=true", remoteDir, cache).Run(); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Update: true}); err == nil || !strings.Contains(err.Error(), "converted line endings") {
		t.Fatalf("expected converted cache rejection, got %v", err)
	}
	if err := os.Rename(cache, cache+".legacy"); err != nil {
		t.Fatal(err)
	}
	sync := func(opts pkg.SyncOptions) string {
		t.Helper()
		d, _, err := pkg.SyncWithOptions(appDir, opts)
		if err != nil {
			t.Fatal(err)
		}
		return d[0].Rev
	}
	if _, _, err := pkg.SyncWithOptions(appDir, pkg.SyncOptions{Offline: true}); err == nil {
		t.Fatal("offline fetched missing cache")
	}
	if sync(pkg.SyncOptions{Locked: true}) != first {
		t.Fatal("followed moved tag")
	}
	if sync(pkg.SyncOptions{Update: true}) == first {
		t.Fatal("explicit update ignored moved tag")
	}
	if err := exec.Command("git", "-C", cache, "checkout", "--detach", first).Run(); err != nil {
		t.Fatal(err)
	}
	if _, err := pkg.ResolveDeps(appDir, false); err == nil {
		t.Fatal("accepted wrong cached revision")
	}
	if sync(pkg.SyncOptions{}) == first {
		t.Fatal("didn't restore lock")
	}
	manifest := filepath.Join(appDir, "anima.toml")
	raw, err := os.ReadFile(manifest)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(manifest, []byte(strings.Replace(string(raw), `tag = "v1.0.0"`, `branch = "stable"`, 1)), 0644); err != nil {
		t.Fatal(err)
	}
	if _, _, err := pkg.Sync(appDir); err == nil {
		t.Fatal("ignored source change")
	}
	if sync(pkg.SyncOptions{Update: true}) != first {
		t.Fatal("wrong branch")
	}
	runGit("branch", "-f", "stable", "HEAD")
	if sync(pkg.SyncOptions{}) != first || sync(pkg.SyncOptions{Update: true}) == first {
		t.Fatal("branch pin/update failed")
	}
	if err := os.WriteFile(filepath.Join(cache, "src", "lib.anm"), []byte("# dirty\n"), 0644); err != nil {
		t.Fatal(err)
	}
	if _, err := loader.Load(mainPath); err == nil || !strings.Contains(err.Error(), "checksum mismatch") {
		t.Fatalf("accepted dirty dependency: %v", err)
	}
	for _, opts := range []pkg.SyncOptions{{}, {Offline: true}, {Update: true}} {
		if _, _, err := pkg.SyncWithOptions(appDir, opts); err == nil {
			t.Fatalf("dirty cache accepted: %+v", opts)
		}
	}

}

func TestCircularDependencyRejected(t *testing.T) {
	ws := t.TempDir()
	aDir := filepath.Join(ws, "a")
	bDir := filepath.Join(ws, "b")
	_ = os.MkdirAll(aDir, 0755)
	_ = os.MkdirAll(bDir, 0755)
	_ = os.WriteFile(filepath.Join(aDir, "anima.toml"), []byte("[package]\nname = \"a\"\n[dependencies]\nb = { path = \"../b\" }\n"), 0644)
	_ = os.WriteFile(filepath.Join(bDir, "anima.toml"), []byte("[package]\nname = \"b\"\n[dependencies]\na = { path = \"../a\" }\n"), 0644)

	if _, err := pkg.ResolveDeps(aDir, false); err == nil || !strings.Contains(err.Error(), "circular") {
		t.Fatalf("expected circular dependency error, got: %v", err)
	}
}

func TestChecksumSymlinkRoot(t *testing.T) {
	root := t.TempDir()
	lib := filepath.Join(root, "lib")
	link := filepath.Join(root, "linked")
	if err := os.Mkdir(lib, 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(lib, link); err != nil {
		t.Skip(err)
	}
	before, err := pkg.ComputeDirChecksum(link)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(t.TempDir(), filepath.Join(lib, "build")); err != nil {
		t.Fatal(err)
	}
	if sum, err := pkg.ComputeDirChecksum(link); err != nil || sum != before {
		t.Fatalf("build output link affected checksum: %v", err)
	}
	if err := os.WriteFile(filepath.Join(lib, "lib.anm"), []byte("# changed"), 0644); err != nil {
		t.Fatal(err)
	}
	after, err := pkg.ComputeDirChecksum(link)
	if err != nil || before == after {
		t.Fatalf("missed symlink change: %v", err)
	}
}
