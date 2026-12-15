package stdlib

import (
	"embed"
	"strings"
)

//go:embed *.anm
var sources embed.FS

// Source returns Anima modules bundled with the compiler, not runtime intrinsics.
func Source(path string) (string, bool) {
	name, ok := strings.CutPrefix(path, "std.")
	if !ok || strings.ContainsAny(name, "./\\") {
		return "", false
	}
	src, err := sources.ReadFile(name + ".anm")
	return string(src), err == nil
}

// ModuleSpec describes each formally-verified standard library modules.
type ModuleSpec struct {
	Path                  string
	Description           string
	VerificationGuarantee string
}

var Modules = []ModuleSpec{
	{
		Path:                  "std.regex",
		Description:           "Portable UTF-8 regular expressions (fullmatch, is_match, search, find_all)",
		VerificationGuarantee: "Typed Result errors for syntax and runtime budgets, proven find_all limit in 1..4096, bounded non-backtracking NFA",
	},

	{
		Path:                  "std.compress",
		Description:           "Lossless LZ4 block compression of ByteView data (lz4_compress, lz4_decompress)",
		VerificationGuarantee: "Decompression limit proved in 0..16777216 bytes and checked at runtime. Malformed or oversized blocks return Err before allocating output.",
	},
	{
		Path:                  "std.datetime",
		Description:           "Gregorian calendar, RFC3339, Unix seconds and milliseconds, numeric offsets and selected named time zones",
		VerificationGuarantee: "Anima source verified with the caller; checked arithmetic and indexing; invalid dates, offsets and unsupported zones return Err",
	},
	{
		Path:                  "std.toml",
		Description:           "TOML configuration subset: tables, strings, decimal integers, booleans and arrays",
		VerificationGuarantee: "Anima source verified with the caller; checked indexing and Result errors for malformed input, duplicate keys and typed lookup failures",
	},
	{
		Path:                  "std.csv",
		Description:           "Read and write rectangular CSV tables with escaped quotes and multiline fields",
		VerificationGuarantee: "Anima source verified with the caller; checked byte and list access; malformed records return Err",
	},
	{
		Path:                  "std.decimal",
		Description:           "Fixed-point signed decimals with explicit scales, exact parsing, formatting, addition, subtraction and rounded rescaling",
		VerificationGuarantee: "Anima source verified with the caller; invalid scales, precision loss in exact mode and overflow return Err",
	},

	{
		Path:                  "std.sort",
		Description:           "Sort integer or string lists without mutating the input",
		VerificationGuarantee: "Typed lists; numeric or byte order",
	},
	{
		Path:                  "std.set",
		Description:           "Integer and string sets, union, intersection, difference and sorted snapshots",
		VerificationGuarantee: "Bundled Anima source checked with the caller",
	},
	{
		Path:                  "std.deque",
		Description:           "Double-ended queues for integers and strings",
		VerificationGuarantee: "Checked ring indices, explicit full and empty results",
	},
	{
		Path:                  "std.strings",
		Description:           "Split, join, trim, search, ASCII case conversion and checked decimal conversion",
		VerificationGuarantee: "Typed string lists; malformed and overflowing integers return Err",
	},
	{
		Path:                  "std.utf8",
		Description:           "Strict UTF-8 decoding and Unicode scalar counts",
		VerificationGuarantee: "Invalid encodings and NUL are rejected, not replaced or truncated",
	},
	{
		Path:                  "std.fp",
		Description:           "Total-terminating higher-order combinators (map, filter, fold, sum, zip, take, drop, find, any, all, flat_map, filter_ok, unwrap_or, and_then)",
		VerificationGuarantee: "Guaranteed termination without decreases clauses + linear length/sum bound propagation in AnimaSMT",
	},
	{
		Path:                  "std.concurrent",
		Description:           "Bounded ThreadPool, Channel, Mutex, Semaphore, and parallel_map",
		VerificationGuarantee: "Petri Net pool conservation + shutdown leak detection + deadlock/starvation checks",
	},
	{
		Path:                  "std.socket",
		Description:           "TCP listener and stream sockets (listen_tcp, connect_tcp, accept, send_text, recv_text, send_bytes, recv_bytes, close) and UDP sockets (bind_udp, send_to, recv_from, close)",
		VerificationGuarantee: "Ownership and typestate checking: every socket has one owner that closes it on every path; no use after close or move, no sharing of a stream or a UDP socket between threads; ports, receive sizes and waits proved in range",
	},
	{
		Path:                  "std.requests",
		Description:           "HTTP/HTTPS client (get, post, get_headers, post_headers, bounded streaming download, Session, get_async, gather)",
		VerificationGuarantee: "Mandatory bounded timeout_ms: int[1..300_000] liveness contract + Petri Future consumption checks",
	},
	{
		Path:                  "std.json",
		Description:           "Schema-verified JSON encode/decode[EntityType]",
		VerificationGuarantee: "Runtime boundary sanitization enforcing every refinement int[lo..hi] range and SPARK entity invariant",
	},
	{
		Path:                  "std.bytes",
		Description:           "Immutable byte views for binary protocols: read (len, read_u8, read_u16_be, read_u32_be, slice) and build (from_str, from_hex, u8, u16_be, u32_be, random, concat, to_hex)",
		VerificationGuarantee: "AoRTE static bounds proofs via AnimaSMT eliminating out-of-bounds buffer reads; the length of every view that is built is known, and every number written is proved to fit its bytes",
	},
	{
		Path:                  "std.crypto",
		Description:           "Cryptographic hashing & constant-time MAC verification (sha256, hmac_sha256, constant_time_eq)",
		VerificationGuarantee: "Side-channel constant-time equality & OpenSSL 3.0 native parity",
	},
	{
		Path:                  "std.fs",
		Description:           "Text and binary file I/O, bounded reads, append, sync, mkdir and sorted read_dir",
		VerificationGuarantee: "Linear File Typestate close checks + atomic temp-rename writes",
	},
	{
		Path:                  "std.path",
		Description:           "Lexical slash paths (join, base, dir, ext)",
		VerificationGuarantee: "Pure string operations; no filesystem access or symlink resolution",
	},
	{
		Path:                  "std.cli",
		Description:           "Process arguments (args), decimal integers (parse_int) and environment (env_get)",
		VerificationGuarantee: "Missing variables use Option[str]; invalid or out-of-range integers return Err",
	},
	{
		Path:                  "std.argparse",
		Description:           "Declarative command-line flags, string and integer options, positionals and automatic help",
		VerificationGuarantee: "Anima source verified with the caller; checked indexing; parse errors returned as Result",
	},
	{
		Path:                  "std.time",
		Description:           "Wall clock (now_ms), monotonic_ms for durations and bounded sleep (sleep_ms)",
		VerificationGuarantee: "Sleep duration proved in 0..86_400_000 ms",
	},
	{
		Path:                  "std.io",
		Description:           "Interactive terminal I/O: read_line and prompt return Result[str, str]; write and write_err send text without a newline to stdout and stderr respectively",
		VerificationGuarantee: "End of input is an Err value the program must handle, so a closed stdin cannot crash it; every line is bounded and NUL-free, identically on the VM and native backends",
	},
	{
		Path:                  "std.context",
		Description:           "Shared cooperative cancellation and monotonic time budgets",
		VerificationGuarantee: "Budget in 0..300000 ms; cancellation does not interrupt in-flight calls",
	},
	{
		Path:                  "std.log",
		Description:           "Structured JSON lines on stderr",
		VerificationGuarantee: "Typed string fields encoded separately from level and message",
	},
}
