package native

import (
	"errors"
	"os"
	"strings"
	"testing"
)

type fakeFileInfo struct{ os.FileInfo }

func (fakeFileInfo) IsDir() bool { return false }

func TestDetectToolchainWindows(t *testing.T) {
	noPath := func(string) (string, error) { return "", errors.New("not found") }
	noStat := func(string) (os.FileInfo, error) { return nil, os.ErrNotExist }

	t.Run("prefers gcc in PATH", func(t *testing.T) {
		look := func(name string) (string, error) {
			if name == "gcc" {
				return `C:\msys64\ucrt64\bin\gcc.exe`, nil
			}
			return "", errors.New("not found")
		}
		tc, err := detectToolchainForOS("windows", "", look, noStat, nil)
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if tc.Kind != ToolchainGCC || !tc.IsWindows || tc.UseMSVC {
			t.Fatalf("unexpected toolchain: %+v", tc)
		}
	})

	t.Run("detects clang targeting mingw vs msvc", func(t *testing.T) {
		look := func(name string) (string, error) {
			if name == "clang" {
				return `C:\Program Files\LLVM\bin\clang.exe`, nil
			}
			return "", errors.New("not found")
		}
		tcMinGW, err := detectToolchainForOS("windows", "", look, noStat, func(string) string { return "x86_64-w64-windows-gnu" })
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if tcMinGW.Kind != ToolchainClang || tcMinGW.UseMSVC {
			t.Fatalf("expected mingw clang, got %+v", tcMinGW)
		}

		tcMSVC, err := detectToolchainForOS("windows", "", look, noStat, func(string) string { return "x86_64-pc-windows-msvc" })
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if tcMSVC.Kind != ToolchainClang || !tcMSVC.UseMSVC {
			t.Fatalf("expected msvc-target clang, got %+v", tcMSVC)
		}
	})

	t.Run("detects MSVC cl.exe and ANIMA_CC=msvc", func(t *testing.T) {
		look := func(name string) (string, error) {
			if name == "cl" {
				return `C:\VS\VC\Tools\MSVC\14.40\bin\Hostx64\x64\cl.exe`, nil
			}
			return "", errors.New("not found")
		}
		tc, err := detectToolchainForOS("windows", "msvc", look, noStat, nil)
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if tc.Kind != ToolchainMSVC || !tc.UseMSVC {
			t.Fatalf("expected msvc toolchain, got %+v", tc)
		}
	})

	t.Run("falls back to MSYS2 standard path", func(t *testing.T) {
		stat := func(p string) (os.FileInfo, error) {
			if p == `C:\msys64\ucrt64\bin\gcc.exe` {
				return fakeFileInfo{}, nil
			}
			return nil, os.ErrNotExist
		}
		tc, err := detectToolchainForOS("windows", "", noPath, stat, nil)
		if err != nil {
			t.Fatalf("unexpected err: %v", err)
		}
		if tc.Kind != ToolchainGCC || tc.Path != `C:\msys64\ucrt64\bin\gcc.exe` {
			t.Fatalf("unexpected fallback toolchain: %+v", tc)
		}
	})
}

func TestBuildCommandArgs(t *testing.T) {
	t.Run("windows MSVC command", func(t *testing.T) {
		tc := Toolchain{Kind: ToolchainMSVC, Path: "cl.exe", IsWindows: true, UseMSVC: true}
		cmd, cleanup := buildCommand(tc, "prog.c", "prog")
		joined := strings.Join(cmd.Args, " ")
		if !strings.Contains(joined, "/std:c11") || !strings.Contains(joined, "/Fe:prog.exe") || !strings.Contains(joined, "ws2_32.lib") || !strings.Contains(joined, "bcrypt.lib") {
			t.Fatalf("unexpected MSVC args: %s", joined)
		}
		if len(cleanup) != 1 || !strings.HasSuffix(cleanup[0], ".obj") || cleanup[0] == "prog.obj" {
			t.Fatalf("expected temp .obj cleanup distinct from prog.obj, got %v", cleanup)
		}
		_ = os.Remove(cleanup[0])
	})

	t.Run("windows MinGW command", func(t *testing.T) {
		tc := Toolchain{Kind: ToolchainGCC, Path: "gcc.exe", IsWindows: true, UseMSVC: false}
		cmd, cleanup := buildCommand(tc, "prog.c", "prog")
		joined := strings.Join(cmd.Args, " ")
		if !strings.Contains(joined, "-std=c11") || !strings.Contains(joined, "-o prog.exe") || !strings.Contains(joined, "-lws2_32") || !strings.Contains(joined, "-lbcrypt") {
			t.Fatalf("unexpected MinGW args: %s", joined)
		}
		if len(cleanup) != 0 {
			t.Fatalf("expected no cleanup files, got %v", cleanup)
		}
	})

	t.Run("windows clang-msvc command", func(t *testing.T) {
		tc := Toolchain{Kind: ToolchainClang, Path: "clang.exe", IsWindows: true, UseMSVC: true}
		cmd, _ := buildCommand(tc, "prog.c", "prog.exe")
		joined := strings.Join(cmd.Args, " ")
		if !strings.Contains(joined, "-std=c11") || !strings.Contains(joined, "-llibssl") || !strings.Contains(joined, "-lws2_32") {
			t.Fatalf("unexpected clang-msvc args: %s", joined)
		}
	})
}
