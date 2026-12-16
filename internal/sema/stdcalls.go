package sema

import (
	"fmt"
	"sort"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
)

// Both backends take the arguments of a standard function or handle method
// by position, in the order they are written, and read them without looking
// at how many there are or what they are: a missing one stops the VM with a
// Go panic and the native build with it, and one of another kind is read as
// an empty string or as 0. So the call is checked here against what the
// function takes.

// stdArg is what a parameter of a standard function takes.
type stdArg int

const (
	argAny  stdArg = iota
	argInt         // an int
	argStr         // a str
	argList        // a list
	argStrings
	argInts
	argHeaders
	argFn0  // a function of no argument
	argFn1  // a function of one argument
	argElem // what the handle keeps: the T of a Channel[T] or of a Mutex
	argView // a ByteView
)

type stdParam struct {
	name string
	kind stdArg
	opt  bool // may be left out; only at the end
	// An int the kernel proves in lo..hi (ProgramInfo.ArgRanges).
	ranged bool
	lo, hi int64
}

// stdSig is what a standard function takes. One with timeout also takes
// `timeout_ms`, by keyword after the others or by position in their place.
type stdSig struct {
	params  []stdParam
	timeout bool
}

func sig(params ...stdParam) stdSig { return stdSig{params: params} }

func (s stdSig) withTimeout() stdSig { s.timeout = true; return s }

func intP(name string) stdParam    { return stdParam{name: name, kind: argInt} }
func strP(name string) stdParam    { return stdParam{name: name, kind: argStr} }
func anyP(name string) stdParam    { return stdParam{name: name, kind: argAny} }
func viewP(name string) stdParam   { return stdParam{name: name, kind: argView} }
func (p stdParam) maybe() stdParam { p.opt = true; return p }
func (p stdParam) within(lo, hi int64) stdParam {
	p.ranged, p.lo, p.hi = true, lo, hi
	return p
}

// A port is a number of 16 bits; 0 asks the system for a free one.
func portP() stdParam { return intP("port").within(0, 65535) }

// MaxCompressBytes bounds the uncompressed size of one independent LZ4 block.
const MaxCompressBytes = 1 << 24

// MaxRecvText is the most bytes one recv_text asks for.
const MaxRecvText = 1 << 20

// What a program may ask of the machine in one call. Both runtimes hold a
// value to its range again (Within): the kernel proves it, and this is for
// what the kernel did not read.
const (
	MaxWorkers  = 256        // threads of a ThreadPool, connections of a Session
	MaxQueueCap = 1 << 16    // tasks waiting in a ThreadPool, values in a Channel
	MaxPermits  = 1 << 16    // permits a Semaphore starts with
	MaxSleepMs  = 86_400_000 // a day
	MaxRandom   = 1 << 16    // bytes one bytes.random makes
	MaxDatagram = 65535      // bytes one recv_from reads: no datagram holds more
	MaxLine     = 1 << 16    // bytes of one line io.read_line gives
)

// Within is v held to lo..hi.
func Within(v, lo, hi int64) int64 { return min(max(v, lo), hi) }

// stdSigs is keyed by `std.module.function` and by `handle.method`.
var stdSigs = map[string]stdSig{
	"std.sort.ints":    sig(stdParam{name: "items", kind: argInts}),
	"std.sort.strings": sig(stdParam{name: "items", kind: argStrings}),

	"std.strings.split":       sig(strP("text"), strP("sep")),
	"std.strings.join":        sig(stdParam{name: "parts", kind: argStrings}, strP("sep")),
	"std.strings.trim":        sig(strP("text")),
	"std.strings.lower_ascii": sig(strP("text")),
	"std.strings.upper_ascii": sig(strP("text")),
	"std.strings.starts_with": sig(strP("text"), strP("prefix")),
	"std.strings.ends_with":   sig(strP("text"), strP("suffix")),
	"std.strings.contains":    sig(strP("text"), strP("part")),
	"std.strings.parse_int":   sig(strP("text")),
	"std.utf8.decode":         sig(viewP("data")),
	"std.utf8.count":          sig(strP("text")),
	"std.socket.listen_tcp":   sig(strP("host"), portP()),
	"std.socket.connect_tcp":  sig(strP("host"), portP()),
	"std.socket.bind_udp":     sig(strP("host"), portP()),

	"std.requests.get_headers":  sig(strP("url"), stdParam{name: "headers", kind: argHeaders}).withTimeout(),
	"std.requests.post_headers": sig(strP("url"), strP("body"), stdParam{name: "headers", kind: argHeaders}).withTimeout(),
	"std.requests.download":     sig(strP("url"), stdParam{name: "headers", kind: argHeaders}, strP("path"), intP("max_bytes").within(1, 1<<30)).withTimeout(),
	"std.requests.get":          sig(strP("url")).withTimeout(),
	"std.requests.post":         sig(strP("url"), strP("body")).withTimeout(),
	"std.requests.Session":      sig(intP("pool_size").within(1, MaxWorkers).maybe()),
	"std.requests.gather":       sig(stdParam{name: "futures", kind: argList}),

	"std.concurrent.ThreadPool":   sig(intP("workers").within(1, MaxWorkers), intP("queue_cap").within(1, MaxQueueCap)),
	"std.concurrent.Channel":      sig(intP("cap").within(1, MaxQueueCap).maybe()),
	"std.concurrent.Mutex":        sig(anyP("value")),
	"std.concurrent.Semaphore":    sig(intP("permits").within(1, MaxPermits)),
	"std.concurrent.parallel_map": sig(stdParam{name: "xs", kind: argList}, stdParam{name: "f", kind: argFn1}),

	"std.json.encode": sig(anyP("value")),
	"std.json.decode": sig(strP("text")),

	"std.regex.fullmatch": sig(strP("pattern"), strP("text")),
	"std.regex.is_match":  sig(strP("pattern"), strP("text")),
	"std.regex.search":    sig(strP("pattern"), strP("text")),
	"std.regex.find_all":  sig(strP("pattern"), strP("text"), intP("limit").within(1, MaxRegexMatches)),

	"std.bytes.from_str": sig(strP("text")),
	"std.bytes.from_hex": sig(strP("hex")),
	"std.bytes.u8":       sig(intP("value").within(0, 0xFF)),
	"std.bytes.u16_be":   sig(intP("value").within(0, 0xFFFF)),
	"std.bytes.u32_be":   sig(intP("value").within(0, 0xFFFFFFFF)),
	"std.bytes.random":   sig(intP("n").within(0, MaxRandom)),

	"std.compress.lz4_compress":   sig(viewP("data")),
	"std.compress.lz4_decompress": sig(viewP("data"), intP("max_bytes").within(0, MaxCompressBytes)),

	"std.crypto.sha256":           sig(strP("text")),
	"std.crypto.hmac_sha256":      sig(strP("key"), strP("text")),
	"std.crypto.constant_time_eq": sig(strP("a"), strP("b")),

	"std.fs.open":               sig(strP("path"), strP("mode").maybe()),
	"std.fs.read_bytes":         sig(strP("path"), intP("max_bytes").within(1, MaxRecvText)),
	"std.fs.write_bytes_atomic": sig(strP("path"), viewP("data")),
	"std.fs.read_dir":           sig(strP("path")),
	"std.fs.mkdir":              sig(strP("path")),
	"std.path.join":             sig(strP("dir"), strP("name")),
	"std.path.base":             sig(strP("path")),
	"std.path.dir":              sig(strP("path")),
	"std.path.ext":              sig(strP("path")),
	"std.fs.read_text":          sig(strP("path")),
	"std.fs.write_atomic":       sig(strP("path"), strP("text")),

	"std.cli.args":      sig(),
	"std.cli.target_os": sig(),
	"std.cli.env_get":   sig(strP("name")),
	"std.cli.parse_int": sig(strP("text")),

	"std.io.read_line": sig(),
	"std.io.prompt":    sig(strP("text")),
	"std.io.write":     sig(strP("text")),
	"std.io.write_err": sig(strP("text")),

	"std.time.now_ms":       sig(),
	"std.time.monotonic_ms": sig(),
	"std.time.sleep_ms":     sig(intP("ms").within(0, MaxSleepMs)),

	"sock.TcpListener.port":   sig(),
	"sock.TcpListener.accept": sig().withTimeout(),
	"sock.TcpListener.close":  sig(),

	"sock.TcpStream.send_text":  sig(strP("text")),
	"sock.TcpStream.recv_text":  sig(intP("max_bytes").within(1, MaxRecvText).maybe()),
	"sock.TcpStream.send_bytes": sig(viewP("data")),
	"sock.TcpStream.recv_bytes": sig(intP("max_bytes").within(1, MaxRecvText)).withTimeout(),
	"sock.TcpStream.close":      sig(),

	"sock.UdpSocket.port":      sig(),
	"sock.UdpSocket.send_to":   sig(viewP("data"), strP("host"), intP("port").within(1, 65535)),
	"sock.UdpSocket.recv_from": sig(intP("max_bytes").within(1, MaxDatagram)).withTimeout(),
	"sock.UdpSocket.close":     sig(),

	"fs.File.read_text":   sig(),
	"fs.File.read_bytes":  sig(intP("max_bytes").within(1, MaxRecvText)),
	"fs.File.write_bytes": sig(viewP("data")),
	"fs.File.sync":        sig(),
	"fs.File.write_text":  sig(strP("text")),
	"fs.File.close":       sig(),

	"req.Session.get":       sig(strP("url")).withTimeout(),
	"req.Session.post":      sig(strP("url"), strP("body")).withTimeout(),
	"req.Session.get_async": sig(strP("url")).withTimeout(),
	"req.Session.close":     sig(),

	"Future.await": sig(),

	"conc.ThreadPool.submit":   sig(stdParam{name: "task", kind: argFn0}),
	"conc.ThreadPool.shutdown": sig(),

	"conc.Channel.send":  sig(stdParam{name: "value", kind: argElem}),
	"conc.Channel.recv":  sig(),
	"conc.Channel.close": sig(),

	"conc.Mutex.get":       sig(),
	"conc.Mutex.set":       sig(stdParam{name: "value", kind: argElem}),
	"conc.Mutex.with_lock": sig(stdParam{name: "f", kind: argFn1}),

	"conc.Semaphore.acquire": sig(),
	"conc.Semaphore.release": sig(),

	"bytes.ByteView.len":         sig(),
	"bytes.ByteView.read_u8":     sig(intP("offset")),
	"bytes.ByteView.read_u16_be": sig(intP("offset")),
	"bytes.ByteView.read_u32_be": sig(intP("offset")),
	"bytes.ByteView.slice":       sig(intP("lo"), intP("hi")),
	"bytes.ByteView.concat":      sig(viewP("other")),
	"bytes.ByteView.to_hex":      sig(),
	"bytes.ByteView.to_str":      sig(),
}

// gatherType is what req.gather(futures) gives: the results of the futures,
// in order. They are known when the futures are written out and all give
// the same type.
func (c *checker) gatherType(e *ast.CallExpr) (Type, error) {
	var elem Type = UnknownType{}
	if lit, ok := c.stdArgs(e)[0].Value.(*ast.ListLit); ok {
		for i, x := range lit.Elems {
			ht, ok := c.info.ExprTypes[x].(*HandleType)
			if !ok || ht.Name != "Future" {
				if t := c.info.ExprTypes[x]; t != nil && t.Kind() != KindUnknown {
					return nil, fmt.Errorf("%s: gather takes futures, got %s", x.GetSpan(), t)
				}
				ht = &HandleType{Name: "Future", Elem: UnknownType{}}
			}
			switch {
			case i == 0:
				elem = ht.Elem
			// What `Err("e")` leaves open is not what `Ok("s")` gives.
			case !knownType(elem) || !knownType(ht.Elem) || !sameWhole(elem, ht.Elem):
				elem = UnknownType{}
			}
		}
	}
	if elem == nil {
		elem = UnknownType{}
	}
	return &ListType{Elem: elem}, nil
}

// stdArgs are the arguments a standard call is given: those written, after
// the piped value when the call is a pipeline stage (`x |> o.f(a)` is
// o.f(x, a)).
func (c *checker) stdArgs(e *ast.CallExpr) []ast.CallArg {
	x := c.piped[e]
	if x == nil {
		return e.Args
	}
	return append([]ast.CallArg{{Value: x, Span: x.GetSpan()}}, e.Args...)
}

// checkStdCall checks the arguments of a call to a standard function or to a
// method of a standard handle. The arguments have been type-checked.
func (c *checker) checkStdCall(e *ast.CallExpr, fe *ast.FieldExpr) error {
	var key, what string
	var elem Type
	switch t := c.info.ExprTypes[fe.Object].(type) {
	case *ModuleType:
		key = t.Path + "." + fe.Field
		what = key
	case *HandleType:
		key = t.Name + "." + fe.Field
		what = fe.Field + "() of a " + t.Name
		elem = t.Elem
	default:
		return nil
	}
	s, ok := stdSigs[key]
	if !ok {
		return nil
	}
	args := c.stdArgs(e)
	named := false // timeout_ms is given by keyword
	for _, a := range args {
		named = named || (s.timeout && a.Name == "timeout_ms")
	}
	given := 0
	var ranges []ArgRange
	for i, a := range args {
		at := c.info.ExprTypes[a.Value]
		if a.Mut || a.Own {
			return fmt.Errorf("%s: %s takes its arguments as they are: no `mut` or `own`", a.Span, what)
		}
		if a.Name == "timeout_ms" && s.timeout {
			if i != len(args)-1 {
				return fmt.Errorf("%s: timeout_ms is the last argument of %s", a.Span, what)
			}
			continue
		}
		if i >= len(s.params) {
			if s.timeout && !named && i == len(s.params) && a.Name == "" {
				// The timeout, by position.
				continue
			}
			return fmt.Errorf("%s: %s takes %s, got %d", e.Span, what, s.takes(), len(args))
		}
		p := s.params[i]
		if a.Name != "" && a.Name != p.name {
			return fmt.Errorf("%s: argument %d of %s is %q: arguments are taken in order, so it cannot be given as %q here", a.Span, i+1, what, p.name, a.Name)
		}
		given++
		if err := c.checkStdArg(a, at, p, what, i+1, elem); err != nil {
			return err
		}
		if p.ranged {
			ranges = append(ranges, ArgRange{Expr: a.Value, Name: p.name, Range: NewIntRange(p.lo, p.hi, "")})
		}
	}
	if len(ranges) > 0 {
		c.info.ArgRanges[e] = ranges
	}
	for _, p := range s.params[given:] {
		if !p.opt {
			return fmt.Errorf("%s: %s takes %s, got %d", e.Span, what, s.takes(), len(args))
		}
	}
	// What the function of with_lock gives is what the mutex then holds.
	if key == "conc.Mutex.with_lock" && len(args) == 1 {
		if ft, ok := c.info.ExprTypes[args[0].Value].(*FuncType); ok && knownType(elem) {
			if !c.kept(elem, ft.Return, nil) {
				return fmt.Errorf("%s: the function of with_lock gives what the mutex holds, %s, got %s", args[0].Value.GetSpan(), elem, ft.Return)
			}
		}
	}
	return nil
}

func (c *checker) checkStdArg(a ast.CallArg, at Type, p stdParam, what string, n int, elem Type) error {
	bad := func(want string) error {
		return fmt.Errorf("%s: argument %d of %s is %s, got %s", a.Value.GetSpan(), n, what, want, at)
	}
	if at == nil {
		return nil
	}
	unknown := generic(at)
	switch p.kind {
	case argInt:
		if at.Kind() != KindInt && !unknown {
			return bad("an int")
		}
	case argStr:
		if at.Kind() != KindStr && !unknown {
			return bad("a str")
		}
	case argList:
		if at.Kind() != KindList && !unknown {
			return bad("a list")
		}
	case argHeaders:
		if !c.assignable(&MapType{Key: StrType{}, Val: StrType{}}, at, a.Value) {
			return bad("a map[str, str]")
		}
	case argStrings, argInts:
		lt, ok := at.(*ListType)
		if lit, empty := a.Value.(*ast.ListLit); empty && len(lit.Elems) == 0 {
			break
		}
		if p.kind == argStrings && (!ok || lt.Elem == nil || lt.Elem.Kind() != KindStr) {
			return bad("a list[str]")
		}
		if p.kind == argInts && (!ok || lt.Elem == nil || lt.Elem.Kind() != KindInt) {
			return bad("a list[int]")
		}
	case argFn0, argFn1:
		arity := 0
		if p.kind == argFn1 {
			arity = 1
		}
		ft, ok := at.(*FuncType)
		if (!ok && !unknown) || (ok && len(ft.Params) != arity) {
			return bad("a function of " + plural(arity, "argument"))
		}
	case argView:
		if ht, ok := at.(*HandleType); (!ok || ht.Name != "bytes.ByteView") && !unknown {
			return bad("a ByteView")
		}
	case argElem:
		if knownType(elem) && !c.kept(elem, at, a.Value) {
			return bad(elem.String())
		}
	}
	return nil
}

// kept reports whether a value of type actual can be handed to a handle that
// keeps values of type expected and gives them back as such. The kernel does
// not follow a value through a channel or a mutex, so a range is checked
// here, on the types: a variable or a literal has the range of its type.
func (c *checker) kept(expected, actual Type, expr ast.Expr) bool {
	if want, ok := expected.(*IntType); ok && want.IsBounded {
		got, ok := actual.(*IntType)
		return ok && got.IsBounded && want.Lo <= got.Lo && got.Hi <= want.Hi
	}
	if expected.Kind() != actual.Kind() && actual.Kind() != KindUnknown {
		return false
	}
	return c.assignable(expected, actual, expr)
}

// takes describes the number of arguments of s.
func (s stdSig) takes() string {
	min := 0
	for _, p := range s.params {
		if !p.opt {
			min++
		}
	}
	out := plural(len(s.params), "argument")
	if min != len(s.params) {
		out = fmt.Sprintf("%d to %s", min, out)
	}
	if s.timeout {
		out += " and timeout_ms"
	}
	return out
}

// StdMemberSig describes an exported standard-library function or handle method
// for tooling such as LSP completion, hover, and signature help.
type StdMemberSig struct {
	Name   string
	Params []string
	Label  string // e.g. "listen_tcp(host: str, port: int[0..65535])"
}

func formatStdParam(p stdParam) string {
	var ty string
	switch p.kind {
	case argInt:
		if p.ranged {
			ty = fmt.Sprintf("int[%d..%d]", p.lo, p.hi)
		} else {
			ty = "int"
		}
	case argStr:
		ty = "str"
	case argList:
		ty = "list"
	case argStrings:
		ty = "list[str]"
	case argInts:
		ty = "list[int]"
	case argHeaders:
		ty = "map[str, str]"
	case argFn0:
		ty = "fn()"
	case argFn1:
		ty = "fn(x)"
	case argElem:
		ty = "T"
	case argView:
		ty = "ByteView"
	default:
		ty = "any"
	}
	name := p.name
	if p.opt {
		name += "?"
	}
	return fmt.Sprintf("%s: %s", name, ty)
}

// StdlibMemberSigs returns sorted member signatures for a standard module path
// (e.g. "std.io", "std.socket", "std.fp") or handle type name (e.g. "sock.TcpStream",
// "bytes.ByteView").
func StdlibMemberSigs(prefix string) []StdMemberSig {
	if prefix == "std.fp" {
		names := make([]string, 0, len(stageShapes))
		for k := range stageShapes {
			names = append(names, k)
		}
		sort.Strings(names)
		out := make([]StdMemberSig, 0, len(names))
		for _, name := range names {
			var params []string
			switch name {
			case "map", "filter", "flat_map", "find", "any", "all":
				params = []string{"f: fn(x)", "xs?: list"}
			case "fold":
				params = []string{"init: any", "f: fn(acc, x)", "xs?: list"}
			case "take", "drop":
				params = []string{"n: int", "xs?: list"}
			case "unwrap_or":
				params = []string{"default: any", "opt?: Option|Result"}
			case "and_then":
				params = []string{"f: fn(x)", "opt?: Option|Result"}
			default:
				params = []string{"xs?: list"}
			}
			out = append(out, StdMemberSig{
				Name:   name,
				Params: params,
				Label:  fmt.Sprintf("%s(%s)", name, strings.Join(params, ", ")),
			})
		}
		return out
	}

	want := prefix + "."
	var out []StdMemberSig
	for key, s := range stdSigs {
		if !strings.HasPrefix(key, want) {
			continue
		}
		name := strings.TrimPrefix(key, want)
		if strings.Contains(name, ".") {
			continue
		}
		params := s.labels()
		out = append(out, StdMemberSig{
			Name:   name,
			Params: params,
			Label:  fmt.Sprintf("%s(%s)", name, strings.Join(params, ", ")),
		})
	}
	sort.Slice(out, func(i, j int) bool { return out[i].Name < out[j].Name })
	return out
}

func (s stdSig) labels() []string {
	params := make([]string, 0, len(s.params)+1)
	for _, p := range s.params {
		params = append(params, formatStdParam(p))
	}
	if s.timeout {
		params = append(params, "timeout_ms: int[1..300000]")
	}
	return params
}
