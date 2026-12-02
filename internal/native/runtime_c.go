package native

import _ "embed"

// runtimeHeader contains the cross-platform C11 runtime (POSIX/Win32 + Boehm GC + OpenSSL 3.0)
// emitted by `anima build` into generated native executables, and shared as the single source
// of truth with the self-hosted compiler in selfhost/.
//
//go:embed anima_runtime.h
var runtimeHeader string
