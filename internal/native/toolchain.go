package native

import (
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"sort"
	"strings"
)

// ToolchainKind identifies the C11 compiler driver family.
type ToolchainKind string

const (
	ToolchainGCC   ToolchainKind = "gcc"
	ToolchainClang ToolchainKind = "clang"
	ToolchainMSVC  ToolchainKind = "msvc"
)

// Toolchain describes a detected C11 compiler and its target ABI.
type Toolchain struct {
	Kind      ToolchainKind
	Path      string
	IsWindows bool
	UseMSVC   bool // true for cl.exe / clang-cl / clang targeting windows-msvc
}

// DetectToolchain locates an available C11 compiler (gcc, clang, or MSVC cl.exe).
// The ANIMA_CC environment variable overrides auto-detection (accepts "gcc", "clang",
// "cl", "msvc", or an explicit compiler path).
func DetectToolchain() (Toolchain, error) {
	return detectToolchainForOS(runtime.GOOS, os.Getenv("ANIMA_CC"), exec.LookPath, os.Stat, probeTarget)
}

type lookPathFn func(string) (string, error)
type statFn func(string) (os.FileInfo, error)
type targetProbeFn func(compilerPath string) string

func probeTarget(compilerPath string) string {
	out, err := exec.Command(compilerPath, "-dumpmachine").CombinedOutput()
	if err != nil {
		return ""
	}
	return strings.TrimSpace(string(out))
}

func compilerBaseName(compilerPath string) string {
	s := strings.ReplaceAll(compilerPath, "\\", "/")
	if idx := strings.LastIndexByte(s, '/'); idx >= 0 {
		s = s[idx+1:]
	}
	s = strings.ToLower(s)
	return strings.TrimSuffix(s, ".exe")
}

func classifyCompiler(goos, compilerPath string, probe targetProbeFn) Toolchain {
	base := compilerBaseName(compilerPath)
	isWin := goos == "windows"

	switch {
	case base == "cl" || base == "clang-cl":
		return Toolchain{Kind: ToolchainMSVC, Path: compilerPath, IsWindows: isWin, UseMSVC: true}
	case strings.Contains(base, "clang"):
		useMSVC := false
		if isWin && probe != nil {
			triple := strings.ToLower(probe(compilerPath))
			if strings.Contains(triple, "msvc") {
				useMSVC = true
			}
		}
		return Toolchain{Kind: ToolchainClang, Path: compilerPath, IsWindows: isWin, UseMSVC: useMSVC}
	default:
		return Toolchain{Kind: ToolchainGCC, Path: compilerPath, IsWindows: isWin, UseMSVC: false}
	}
}

func detectToolchainForOS(goos, override string, lookPath lookPathFn, stat statFn, probe targetProbeFn) (Toolchain, error) {
	if override = strings.TrimSpace(override); override != "" {
		cand := override
		if strings.EqualFold(cand, "msvc") {
			cand = "cl"
		}
		if p, err := lookPath(cand); err == nil {
			return classifyCompiler(goos, p, probe), nil
		}
		if stat != nil {
			if _, err := stat(cand); err == nil {
				return classifyCompiler(goos, cand, probe), nil
			}
		}
		if goos == "windows" {
			if p := findWindowsCompiler(strings.ToLower(cand), stat); p != "" {
				return classifyCompiler(goos, p, probe), nil
			}
		}
		return Toolchain{}, fmt.Errorf("ANIMA_CC=%q not found in PATH or standard locations", override)
	}

	if goos == "windows" {
		for _, name := range []string{"gcc", "clang", "cl"} {
			if p, err := lookPath(name); err == nil {
				return classifyCompiler(goos, p, probe), nil
			}
		}
		for _, kind := range []string{"gcc", "clang", "cl"} {
			if p := findWindowsCompiler(kind, stat); p != "" {
				return classifyCompiler(goos, p, probe), nil
			}
		}
		return Toolchain{}, fmt.Errorf("no C11 compiler found on Windows (checked gcc, clang, cl.exe in PATH, MSYS2, LLVM, and Visual Studio); install MSYS2 MinGW-w64 (gcc/clang) or Visual Studio Build Tools (cl.exe), or set ANIMA_CC")
	}

	// Unix (Linux, macOS, BSD)
	order := []string{"gcc", "clang", "cc"}
	if goos == "darwin" {
		order = []string{"clang", "gcc", "cc"}
	}
	for _, name := range order {
		if p, err := lookPath(name); err == nil {
			return classifyCompiler(goos, p, probe), nil
		}
	}
	return Toolchain{}, fmt.Errorf("no C11 compiler found (checked %s); install gcc or clang, or set ANIMA_CC", strings.Join(order, ", "))
}

func findWindowsCompiler(want string, stat statFn) string {
	if stat == nil {
		return ""
	}
	exists := func(p string) bool {
		fi, err := stat(p)
		return err == nil && !fi.IsDir()
	}

	switch want {
	case "gcc", "gcc.exe":
		for _, p := range []string{
			`C:\msys64\ucrt64\bin\gcc.exe`,
			`C:\msys64\mingw64\bin\gcc.exe`,
			`C:\msys64\clang64\bin\gcc.exe`,
		} {
			if exists(p) {
				return p
			}
		}
	case "clang", "clang.exe":
		for _, p := range []string{
			`C:\msys64\ucrt64\bin\clang.exe`,
			`C:\msys64\clang64\bin\clang.exe`,
			`C:\msys64\mingw64\bin\clang.exe`,
			`C:\Program Files\LLVM\bin\clang.exe`,
		} {
			if exists(p) {
				return p
			}
		}
	case "cl", "cl.exe", "msvc":
		if vcDir := os.Getenv("VCToolsInstallDir"); vcDir != "" {
			p := filepath.Join(vcDir, "bin", "Hostx64", "x64", "cl.exe")
			if exists(p) {
				return p
			}
		}
		vswhere := filepath.Join(os.Getenv("ProgramFiles(x86)"), "Microsoft Visual Studio", "Installer", "vswhere.exe")
		if exists(vswhere) {
			out, err := exec.Command(vswhere, "-latest", "-products", "*", "-requires", "Microsoft.VisualStudio.Component.VC.Tools.x86.x64", "-property", "installationPath").Output()
			if err == nil {
				install := strings.TrimSpace(string(out))
				if install != "" {
					msvcRoot := filepath.Join(install, "VC", "Tools", "MSVC")
					if entries, err := os.ReadDir(msvcRoot); err == nil {
						var versions []string
						for _, e := range entries {
							if e.IsDir() {
								versions = append(versions, e.Name())
							}
						}
						sort.Strings(versions)
						for i := len(versions) - 1; i >= 0; i-- {
							p := filepath.Join(msvcRoot, versions[i], "bin", "Hostx64", "x64", "cl.exe")
							if exists(p) {
								return p
							}
						}
					}
				}
			}
		}
	}
	return ""
}

// buildCommand constructs the compiler command and any temporary object file to clean up.
func buildCommand(tc Toolchain, cFile, absOut string) (cmd *exec.Cmd, cleanupFiles []string) {
	if tc.IsWindows && !strings.HasSuffix(strings.ToLower(absOut), ".exe") {
		absOut += ".exe"
	}

	if tc.Kind == ToolchainMSVC {
		return buildMSVCCommand(tc, cFile, absOut)
	}
	if tc.IsWindows && tc.UseMSVC {
		return buildWindowsClangMSVCCommand(tc, cFile, absOut)
	}
	if tc.IsWindows {
		return buildMinGWCommand(tc, cFile, absOut), nil
	}
	return buildUnixCommand(tc, cFile, absOut), nil
}

func buildUnixCommand(tc Toolchain, cFile, absOut string) *exec.Cmd {
	args := []string{
		"-std=c11", "-O2", "-Wall",
		"-Werror=implicit-function-declaration",
		"-Wno-unused-function", "-Wno-unused-variable",
		"-Wno-unused-but-set-variable", "-Wno-unused-label",
	}
	if runtime.GOOS == "darwin" {
		for _, prefix := range []string{"/opt/homebrew/opt/bdw-gc", "/opt/homebrew/opt/openssl@3", "/usr/local/opt/bdw-gc", "/usr/local/opt/openssl@3"} {
			if dirExists(filepath.Join(prefix, "include")) {
				args = append(args, "-I"+filepath.Join(prefix, "include"))
			}
			if dirExists(filepath.Join(prefix, "lib")) {
				args = append(args, "-L"+filepath.Join(prefix, "lib"))
			}
		}
		args = append(args, cFile, "-lgc", "-lpthread", "-lssl", "-lcrypto", "-o", absOut)
		return exec.Command(tc.Path, args...)
	}

	args = append(args, cFile, "-Wl,-Bstatic", "-lgc", "-Wl,-Bdynamic", "-lpthread", "-lssl", "-lcrypto", "-o", absOut)
	return exec.Command(tc.Path, args...)
}

func buildMinGWCommand(tc Toolchain, cFile, absOut string) *exec.Cmd {
	args := []string{
		"-std=c11", "-O2", "-Wall",
		"-Werror=implicit-function-declaration",
		"-Wno-unused-function", "-Wno-unused-variable",
		"-Wno-unused-but-set-variable", "-Wno-unused-label",
	}
	// If the compiler lives in <prefix>/bin (e.g. C:\msys64\ucrt64\bin), add its include/lib dirs.
	prefix := filepath.Dir(filepath.Dir(tc.Path))
	if inc := filepath.Join(prefix, "include"); dirExists(inc) {
		args = append(args, "-I"+inc)
	}
	if lib := filepath.Join(prefix, "lib"); dirExists(lib) {
		args = append(args, "-L"+lib)
	}
	if extraInc := os.Getenv("ANIMA_INCLUDE_DIR"); extraInc != "" {
		args = append(args, "-I"+extraInc)
	}
	if extraLib := os.Getenv("ANIMA_LIB_DIR"); extraLib != "" {
		args = append(args, "-L"+extraLib)
	}
	args = append(args, cFile, "-lgc", "-lssl", "-lcrypto", "-lws2_32", "-lbcrypt", "-liphlpapi", "-lcrypt32", "-lshell32", "-o", absOut)
	return exec.Command(tc.Path, args...)
}

func buildWindowsClangMSVCCommand(tc Toolchain, cFile, absOut string) (*exec.Cmd, []string) {
	incDirs, libDirs := discoverWindowsMSVCLibs()
	args := []string{
		"-std=c11", "-O2", "-Wall",
		"-Werror=implicit-function-declaration",
		"-Wno-unused-function", "-Wno-unused-variable",
		"-Wno-unused-but-set-variable", "-Wno-unused-label",
		"-D_DLL",
	}
	for _, d := range incDirs {
		args = append(args, "-I"+d)
	}
	for _, d := range libDirs {
		args = append(args, "-L"+d)
	}
	gcLib, gcIsDLL := pickWindowsGCLib(libDirs)
	if gcIsDLL {
		args = append(args, "-DGC_DLL")
	}
	args = append(args,
		cFile,
		"-l"+strings.TrimSuffix(gcLib, ".lib"),
		"-llibssl", "-llibcrypto",
		"-lws2_32", "-lbcrypt", "-liphlpapi", "-lcrypt32", "-lshell32", "-ladvapi32", "-luser32",
		"-o", absOut,
	)
	return exec.Command(tc.Path, args...), nil
}

func buildMSVCCommand(tc Toolchain, cFile, absOut string) (*exec.Cmd, []string) {
	incDirs, libDirs := discoverWindowsMSVCLibs()
	objFile := filepath.Join(os.TempDir(), fmt.Sprintf("anima-msvc-%d.obj", os.Getpid()))
	if f, err := os.CreateTemp("", "anima-msvc-*.obj"); err == nil {
		objFile = f.Name()
		_ = f.Close()
	}
	gcLib, gcIsDLL := pickWindowsGCLib(libDirs)
	args := []string{
		"/nologo", "/std:c11", "/O2", "/MD", "/W2",
		"/wd4101", "/wd4102", "/wd4189", "/wd4996",
	}
	if gcIsDLL {
		args = append(args, "/DGC_DLL")
	}
	for _, d := range incDirs {
		args = append(args, "/I"+d)
	}
	args = append(args, cFile, "/Fo:"+objFile, "/Fe:"+absOut, "/link")
	for _, d := range libDirs {
		args = append(args, "/LIBPATH:"+d)
	}
	args = append(args,
		gcLib, "libssl.lib", "libcrypto.lib",
		"ws2_32.lib", "bcrypt.lib", "iphlpapi.lib", "crypt32.lib", "shell32.lib", "advapi32.lib", "user32.lib",
	)
	return exec.Command(tc.Path, args...), []string{objFile}
}

func discoverWindowsMSVCLibs() (incDirs []string, libDirs []string) {
	seenInc := map[string]bool{}
	seenLib := map[string]bool{}
	addInc := func(d string) {
		if d != "" && !seenInc[d] && dirExists(d) {
			seenInc[d] = true
			incDirs = append(incDirs, d)
		}
	}
	addLib := func(d string) {
		if d != "" && !seenLib[d] && dirExists(d) {
			seenLib[d] = true
			libDirs = append(libDirs, d)
		}
	}

	if d := os.Getenv("ANIMA_INCLUDE_DIR"); d != "" {
		addInc(d)
	}
	if d := os.Getenv("ANIMA_LIB_DIR"); d != "" {
		addLib(d)
	}
	for _, envVar := range []string{"VCPKG_ROOT", "VCPKG_INSTALLATION_ROOT"} {
		if root := os.Getenv(envVar); root != "" {
			for _, triplet := range []string{"x64-windows", "x64-windows-static"} {
				addInc(filepath.Join(root, "installed", triplet, "include"))
				addLib(filepath.Join(root, "installed", triplet, "lib"))
			}
		}
	}
	for _, root := range []string{`C:\vcpkg`, `C:\Tools\vcpkg`} {
		for _, triplet := range []string{"x64-windows", "x64-windows-static"} {
			addInc(filepath.Join(root, "installed", triplet, "include"))
			addLib(filepath.Join(root, "installed", triplet, "lib"))
		}
	}
	for _, envVar := range []string{"OPENSSL_ROOT_DIR", "OPENSSL_DIR", "GC_DIR", "BDWGC_DIR"} {
		if root := os.Getenv(envVar); root != "" {
			addInc(filepath.Join(root, "include"))
			addLib(filepath.Join(root, "lib"))
			addLib(filepath.Join(root, "lib", "VC", "x64", "MD"))
		}
	}
	return incDirs, libDirs
}

func pickWindowsGCLib(libDirs []string) (string, bool) {
	for _, d := range libDirs {
		if _, err := os.Stat(filepath.Join(d, "gc.lib")); err == nil {
			_, dllErr := os.Stat(filepath.Join(filepath.Dir(d), "bin", "gc.dll"))
			return "gc.lib", dllErr == nil
		}
		if _, err := os.Stat(filepath.Join(d, "gcmt-lib.lib")); err == nil {
			_, dllErr := os.Stat(filepath.Join(filepath.Dir(d), "bin", "gcmt-dll.dll"))
			return "gcmt-lib.lib", dllErr == nil
		}
	}
	return "gc.lib", false
}

func dirExists(p string) bool {
	fi, err := os.Stat(p)
	return err == nil && fi.IsDir()
}
