package vm

import (
	"fmt"
	"strings"
	"unicode/utf8"

	"github.com/xiongnemo/anima/internal/sema"
)

// Keep the grammar, state layout and work accounting in sync with regex_run
// in anima_runtime.h. No host regex engine or locale enters the dialect.
const (
	regexMaxPattern = 1024
	regexMaxText    = 1 << 20
	regexMaxDepth   = 32
	regexMaxStates  = 2048
	regexMaxRepeat  = 255
	regexMaxWork    = 1 << 24
)

type regexRange struct {
	lo, hi rune
	class  rune // d, s, w or uppercase complements; zero for a literal range
}

func (r regexRange) matches(c rune) bool {
	digit := c >= '0' && c <= '9'
	switch r.class {
	case 'd', 'D':
		return digit != (r.class == 'D')
	case 's', 'S':
		space := c == ' ' || c >= '\t' && c <= '\r'
		return space != (r.class == 'S')
	case 'w', 'W':
		word := digit || c == '_' || c >= 'A' && c <= 'Z' || c >= 'a' && c <= 'z'
		return word != (r.class == 'W')
	}
	return c >= r.lo && c <= r.hi
}

// Transitions run from right to left. State zero accepts. A split '|'
// has two epsilon transitions. A class '[' shares its ranges across copies.
type regexState struct {
	op         byte
	out, other int
	ranges     []regexRange
	negate     bool
}

type regexParser struct {
	pattern string
	pos     int
	err     string
	states  []regexState
}

func (p *regexParser) fail(why string) {
	if p.err == "" {
		p.err = fmt.Sprintf("regex at byte %d: %s", p.pos, why)
	}
}

func (p *regexParser) peek() byte {
	if p.pos == len(p.pattern) {
		return 0
	}
	return p.pattern[p.pos]
}

func (p *regexParser) take(c byte) bool {
	if p.peek() != c {
		return false
	}
	p.pos++
	return true
}

func (p *regexParser) emit(s regexState) int {
	if len(p.states) == regexMaxStates {
		p.fail("too many states")
		return 0
	}
	p.states = append(p.states, s)
	return len(p.states) - 1
}

func (p *regexParser) item() regexRange {
	escaped := p.take('\\')
	if p.peek() == 0 {
		p.fail("trailing escape")
		return regexRange{}
	}
	c, width := utf8.DecodeRuneInString(p.pattern[p.pos:])
	p.pos += width
	if escaped {
		switch c {
		case 'd', 's', 'w', 'D', 'S', 'W':
			return regexRange{class: c}
		case 'n':
			c = '\n'
		case 'r':
			c = '\r'
		case 't':
			c = '\t'
		case 'f':
			c = '\f'
		case 'v':
			c = '\v'
		default:
			if !strings.ContainsRune("\\.^$|()[]{}*+?-", c) {
				p.fail("unsupported escape")
			}
		}
	}
	return regexRange{lo: c, hi: c}
}

func (p *regexParser) class(out int) int {
	s := regexState{op: '[', out: out, negate: p.take('^')}
	for p.err == "" && p.peek() != 0 && p.peek() != ']' {
		if p.peek() == '[' {
			p.fail("unescaped [ in class")
			return 0
		}
		r := p.item()
		if p.peek() == '-' && !strings.HasPrefix(p.pattern[p.pos:], "-]") {
			p.pos++
			if p.peek() == 0 || p.peek() == '[' {
				p.fail("invalid range")
				return 0
			}
			end := p.item()
			if r.class != 0 || end.class != 0 || r.lo > end.lo {
				p.fail("invalid range")
				return 0
			}
			r.hi = end.lo
		}
		s.ranges = append(s.ranges, r)
	}
	if len(s.ranges) == 0 || !p.take(']') {
		p.fail("empty or unclosed class")
	}
	return p.emit(s)
}

func (p *regexParser) count() int {
	if p.peek() < '0' || p.peek() > '9' {
		p.fail("expected repeat count")
		return 0
	}
	n := 0
	for p.peek() >= '0' && p.peek() <= '9' {
		n = n*10 + int(p.peek()-'0')
		p.pos++
		if n > regexMaxRepeat {
			p.fail("repeat count exceeds 255")
			return 0
		}
	}
	return n
}

func (p *regexParser) quantifier() (int, int) {
	switch {
	case p.take('*'):
		return 0, -1
	case p.take('+'):
		return 1, -1
	case p.take('?'):
		return 0, 1
	case p.take('{'):
		lo := p.count()
		hi := lo
		if p.take(',') {
			hi = -1
			if p.peek() != '}' {
				hi = p.count()
			}
		}
		if !p.take('}') || hi >= 0 && hi < lo {
			p.fail("invalid repetition")
		}
		return lo, hi
	}
	return 1, 1
}

// The atom occupies [first,stop) and every edge leaving it goes to out.
// Copying it for a bounded repeat only needs to relocate those two kinds
// of edges. For an open repeat the last copy loops through a split.
func (p *regexParser) repeat(first, head, out, lo, hi int) int {
	if hi == 0 || head == out {
		p.states = p.states[:first]
		return out
	}
	stop := len(p.states)
	copies := hi
	if hi == -1 {
		copies = max(1, lo)
	}
	start := out
	for i := 0; i < copies; i++ {
		offset := 0
		if i > 0 {
			offset = len(p.states) - first
			if len(p.states)+stop-first > regexMaxStates {
				p.fail("too many states")
				return 0
			}
			p.states = append(p.states, p.states[first:stop]...)
		}
		next := head + offset
		loop := hi == -1 && i+1 == copies
		exit := start
		if loop || i >= lo {
			split := p.emit(regexState{op: '|', out: start, other: next})
			if loop {
				exit = split
			}
			if i >= lo {
				next = split
			}
		}
		if i > 0 || loop {
			relocate := func(target int) int {
				if target == out {
					return exit
				}
				return target + offset
			}
			for j := first + offset; j < stop+offset; j++ {
				s := &p.states[j]
				s.out = relocate(s.out)
				if s.op == '|' {
					s.other = relocate(s.other)
				}
			}
		}
		start = next
	}
	return start
}

// Concatenation threads the previous state through each atom. Alternatives
// share an exit and a split, including empty alternatives and groups.
func (p *regexParser) expression(depth, out int) int {
	if depth > regexMaxDepth {
		p.fail("group nesting exceeds 32")
		return 0
	}
	alternatives := -1
	for {
		start := out
		for p.err == "" && p.peek() != 0 && p.peek() != ')' && p.peek() != '|' {
			first := len(p.states)
			var head int
			switch c := p.peek(); c {
			case '(':
				p.pos++
				head = p.expression(depth+1, start)
				if !p.take(')') {
					p.fail("unclosed group")
				}
			case '[':
				p.pos++
				head = p.class(start)
			case '^', '$':
				p.pos++
				start = p.emit(regexState{op: c, out: start})
				continue
			case '.':
				p.pos++
				head = p.emit(regexState{op: c, out: start})
			case '*', '+', '?', '{', '}', ']':
				p.fail("unexpected metacharacter")
				return 0
			default:
				head = p.emit(regexState{op: '[', out: start, ranges: []regexRange{p.item()}})
			}
			lo, hi := p.quantifier()
			if p.err != "" {
				return 0
			}
			start = p.repeat(first, head, start, lo, hi)
		}
		if alternatives >= 0 {
			start = p.emit(regexState{op: '|', out: alternatives, other: start})
		}
		if p.err != "" || !p.take('|') {
			return start
		}
		alternatives = start
	}
}

type regexThread struct {
	state, end int
}

// Scan once backwards. At a given boundary, process larger end offsets
// first. The first visit to a state dominates every later visit, even in
// epsilon cycles. Thus each start gets its longest match in a single pass.
func regexScan(states []regexState, head int, text string, full bool) ([]int, string) {
	ends := make([]int, len(text)+1) // end+1; zero means no match
	seen := make([]int, len(states))
	stack := make([]int, 0, len(states))
	current := make([]regexThread, 0, len(states)+1)
	next := make([]regexThread, 0, len(states)+1)
	work := regexMaxWork
	for pos := len(text); ; {
		c, width := utf8.DecodeLastRuneInString(text[:pos])
		if !full || pos == len(text) {
			current = append(current, regexThread{head, pos})
		}
		push := func(state int) {
			if seen[state] != pos+1 {
				seen[state] = pos + 1
				stack = append(stack, state)
			}
		}
		for _, thread := range current {
			push(thread.state)
			for len(stack) > 0 {
				id := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				s := states[id]
				work -= 1 + len(s.ranges)
				if work < 0 {
					return nil, "regex: work limit exceeded"
				}
				switch s.op {
				case 0:
					ends[pos] = thread.end + 1
				case '|':
					push(s.out)
					push(s.other)
				case '^':
					if pos == 0 {
						push(s.out)
					}
				case '$':
					if pos == len(text) {
						push(s.out)
					}
				case '.', '[':
					if pos == 0 {
						continue
					}
					matched := c != '\n'
					if s.op == '[' {
						matched = s.negate
						for _, r := range s.ranges {
							if r.matches(c) {
								matched = !s.negate
								break
							}
						}
					}
					if matched {
						next = append(next, regexThread{s.out, thread.end})
					}
				}
			}
		}
		if pos == 0 || full && len(next) == 0 {
			break
		}
		current, next = next, current[:0]
		pos -= width
	}
	return ends, ""
}

func regexCall(name string, args []Value) Value {
	if args[0].Kind != ValStr || args[1].Kind != ValStr {
		return VErr("regex: expected strings")
	}
	limit := 1
	if name == "std.regex.find_all" {
		if args[2].Kind != ValInt || args[2].Int < 1 || args[2].Int > sema.MaxRegexMatches {
			return VErr("regex: invalid match limit")
		}
		limit = int(args[2].Int)
	}
	pattern, text := args[0].Str, args[1].Str
	if len(pattern) > regexMaxPattern || len(text) > regexMaxText {
		return VErr("regex: input too long")
	}
	if !utf8.ValidString(pattern) || !utf8.ValidString(text) {
		return VErr("regex: invalid UTF-8")
	}
	p := regexParser{pattern: pattern, states: []regexState{{}}}
	head := p.expression(0, 0)
	if p.peek() != 0 {
		p.fail("unmatched )")
	}
	if p.err != "" {
		return VErr(p.err)
	}
	full := name == "std.regex.fullmatch"
	ends, err := regexScan(p.states, head, text, full)
	if err != "" {
		return VErr(err)
	}
	if full {
		return VOk(VBool(ends[0] != 0))
	}
	var matches []Value
	for i := 0; i <= len(text) && len(matches) < limit; {
		end := ends[i] - 1
		if end >= i {
			if name == "std.regex.is_match" {
				return VOk(VBool(true))
			}
			match := VStr(text[i:end])
			if name == "std.regex.search" {
				return VOk(VSome(match))
			}
			matches = append(matches, match)
		}
		// A zero-width match must advance. Only UTF-8 boundaries have ends.
		i = max(end, i+1)
	}
	switch name {
	case "std.regex.is_match":
		return VOk(VBool(false))
	case "std.regex.search":
		return VOk(VNone())
	}
	return VOk(VList(matches))
}
