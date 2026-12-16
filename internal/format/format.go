package format

import (
	"fmt"
	"strings"

	"github.com/xiongnemo/anima/internal/ast"
	"github.com/xiongnemo/anima/internal/lexer"
	"github.com/xiongnemo/anima/internal/loader"
)

// Format formats valid Anima source code into canonical style while preserving
// all comments, string literals, and semantic token structure.
//
// Rules:
//   - LF line endings (`\n`) and a single trailing newline for non-empty files.
//   - Canonical 4-space indentation derived from the nesting stack (tabs expanded to 4 spaces).
//   - No trailing spaces on any line.
//   - No leading blank lines; at most 2 consecutive blank lines at top level and 1 inside blocks.
//   - Canonical inline spacing around `,`, `->`, `=>`, `|>`, and binary comparison/compound ops
//     outside of string literals and comments.
//   - Safety guarantee: the formatted result is re-parsed and verified to preserve the exact
//     non-whitespace token sequence of the input.
func Format(file, src string) (string, error) {
	return format(file, src, loader.ParseModule)
}

func FormatSingle(file, src string) (string, error) {
	return format(file, src, loader.ParseSingle)
}

func format(file, src string, parse func(string, string) (*ast.Program, error)) (string, error) {
	if strings.TrimSpace(src) == "" {
		return "", nil
	}
	if _, err := parse(file, src); err != nil {
		return "", fmt.Errorf("cannot format invalid Anima source: %w", err)
	}
	origToks, err := lexer.Lex(file, src)
	if err != nil {
		return "", fmt.Errorf("lex error: %w", err)
	}

	norm := strings.ReplaceAll(src, "\r\n", "\n")
	norm = strings.ReplaceAll(norm, "\r", "\n")
	rawLines := strings.Split(norm, "\n")

	// Track indentation levels using a stack of original column widths (in spaces, tab=4).
	indentStack := []int{0}
	outLines := make([]string, 0, len(rawLines))
	blankRun := 0
	parenDepth := 0
	inTripleQuote := byte(0)

	for _, raw := range rawLines {
		if inTripleQuote != 0 {
			// Inside a multiline string literal: preserve the line verbatim.
			outLines = append(outLines, raw)
			nextQ, delta := scanTripleQuoteAndParens(raw, inTripleQuote)
			inTripleQuote = nextQ
			parenDepth += delta
			if parenDepth < 0 {
				parenDepth = 0
			}
			continue
		}
		origIndent, rawRest := measureIndent(raw)
		trimmedRight := strings.TrimRight(rawRest, " \t")
		if strings.TrimSpace(trimmedRight) == "" {
			if len(outLines) == 0 {
				continue // skip leading blank lines
			}
			blankRun++
			if blankRun <= 1 {
				outLines = append(outLines, "")
			}
			continue
		}
		blankRun = 0

		isCommentOnly := strings.HasPrefix(trimmedRight, "#")
		nextQ := byte(0)
		delta := 0
		if !isCommentOnly {
			nextQ, delta = scanTripleQuoteAndParens(rawRest, 0)
		}
		rest := trimmedRight
		if nextQ != 0 {
			// Opening line of a multiline string: preserve trailing spaces inside the string.
			rest = rawRest
		}

		var canonIndent string
		if parenDepth > 0 {
			// Inside multiline (...), [...], {...}: preserve relative alignment as 4-space units
			// anchored at the enclosing indent level + 1.
			baseLevel := len(indentStack) - 1
			baseOrig := indentStack[baseLevel]
			if origIndent <= baseOrig {
				canonIndent = strings.Repeat("    ", baseLevel)
			} else {
				extra := (origIndent - baseOrig + 3) / 4
				if extra < 1 {
					extra = 1
				}
				canonIndent = strings.Repeat("    ", baseLevel+extra)
			}
		} else if isCommentOnly {
			// Align comment-only lines to the nearest matching level on the indent stack.
			level := matchIndentLevel(indentStack, origIndent)
			canonIndent = strings.Repeat("    ", level)
		} else {
			top := indentStack[len(indentStack)-1]
			if origIndent > top {
				indentStack = append(indentStack, origIndent)
			} else if origIndent < top {
				for len(indentStack) > 1 && indentStack[len(indentStack)-1] > origIndent {
					indentStack = indentStack[:len(indentStack)-1]
				}
			}
			canonIndent = strings.Repeat("    ", len(indentStack)-1)
		}

		formattedCode := formatLineCode(rest, nextQ != 0)
		outLines = append(outLines, canonIndent+formattedCode)

		if !isCommentOnly {
			inTripleQuote = nextQ
			parenDepth += delta
			if parenDepth < 0 {
				parenDepth = 0
			}
		}
	}

	// Trim trailing blank lines.
	for len(outLines) > 0 && outLines[len(outLines)-1] == "" {
		outLines = outLines[:len(outLines)-1]
	}
	if len(outLines) == 0 {
		return "", nil
	}
	result := strings.Join(outLines, "\n") + "\n"

	// Safety check: re-parse and verify token stream equivalence.
	if _, err := parse(file, result); err != nil {
		return "", fmt.Errorf("internal formatter error (re-parse failed): %w", err)
	}
	newToks, err := lexer.Lex(file, result)
	if err != nil {
		return "", fmt.Errorf("internal formatter error (re-lex failed): %w", err)
	}
	if !tokensEquivalent(origToks, newToks) {
		return "", fmt.Errorf("internal formatter error: token stream changed")
	}
	return result, nil
}

func measureIndent(line string) (int, string) {
	cols := 0
	i := 0
	for i < len(line) {
		if line[i] == ' ' {
			cols++
			i++
		} else if line[i] == '\t' {
			cols += 4
			i++
		} else {
			break
		}
	}
	return cols, line[i:]
}

func matchIndentLevel(stack []int, cols int) int {
	// If deeper than current top, indent one level beyond top (comment before an indented block).
	if cols > stack[len(stack)-1] {
		return len(stack)
	}
	for i := len(stack) - 1; i >= 0; i-- {
		if stack[i] <= cols {
			return i
		}
	}
	return 0
}

func scanTripleQuoteAndParens(line string, inTriple byte) (byte, int) {
	delta := 0
	inStr := byte(0)
	i := 0
	for i < len(line) {
		ch := line[i]
		if inTriple != 0 {
			if ch == '\\' && i+1 < len(line) {
				i += 2
				continue
			}
			if i+2 < len(line) && line[i] == inTriple && line[i+1] == inTriple && line[i+2] == inTriple {
				extra := 0
				for extra < 2 && i+3+extra < len(line) && line[i+3+extra] == inTriple {
					extra++
				}
				i += 3 + extra
				inTriple = 0
				continue
			}
			i++
			continue
		}
		if inStr != 0 {
			if ch == '\\' && i+1 < len(line) {
				i += 2
				continue
			}
			if ch == inStr {
				inStr = 0
			}
			i++
			continue
		}
		if ch == '#' {
			break
		}
		if ch == '"' || ch == '\'' {
			if i+2 < len(line) && line[i+1] == ch && line[i+2] == ch {
				inTriple = ch
				i += 3
				continue
			}
			inStr = ch
			i++
			continue
		}
		switch ch {
		case '(', '[', '{':
			delta++
		case ')', ']', '}':
			delta--
		}
		i++
	}
	return inTriple, delta
}

// formatLineCode splits code from an optional trailing `# comment` and normalizes
// whitespace in the code portion without touching string literals or comments.
func formatLineCode(line string, keepTrailingWS bool) string {
	code, comment := splitCodeComment(line, keepTrailingWS)
	if code == "" {
		return comment
	}
	normCode := normalizeInlineSpacing(code, keepTrailingWS)
	if comment == "" {
		return normCode
	}
	return normCode + "  " + comment
}

func splitCodeComment(line string, keepTrailingWS bool) (string, string) {
	inStr := byte(0)
	inTriple := byte(0)
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if inTriple != 0 {
			if ch == '\\' && i+1 < len(line) {
				i++
				continue
			}
			if i+2 < len(line) && line[i] == inTriple && line[i+1] == inTriple && line[i+2] == inTriple {
				extra := 0
				for extra < 2 && i+3+extra < len(line) && line[i+3+extra] == inTriple {
					extra++
				}
				i += 2 + extra
				inTriple = 0
			}
			continue
		}
		if inStr != 0 {
			if ch == '\\' && i+1 < len(line) {
				i++
				continue
			}
			if ch == inStr {
				inStr = 0
			}
			continue
		}
		if ch == '"' || ch == '\'' {
			if i+2 < len(line) && line[i+1] == ch && line[i+2] == ch {
				inTriple = ch
				i += 2
				continue
			}
			inStr = ch
			continue
		}
		if ch == '#' {
			return strings.TrimRight(line[:i], " \t"), strings.TrimRight(line[i:], " \t")
		}
	}
	if keepTrailingWS {
		return line, ""
	}
	return strings.TrimRight(line, " \t"), ""
}

// normalizeInlineSpacing collapses runs of multiple spaces outside strings/comments
// and ensures canonical spacing around commas and arrows (`->`, `=>`, `|>`).
func normalizeInlineSpacing(code string, keepTrailingWS bool) string {
	var b strings.Builder
	b.Grow(len(code) + 8)
	n := len(code)
	i := 0
	for i < n {
		ch := code[i]
		// Preserve string literals (including """...""", '''...''', f"...", f"""...""") verbatim.
		if ch == '"' || ch == '\'' || (ch == 'f' && i+1 < n && (code[i+1] == '"' || code[i+1] == '\'')) {
			start := i
			if ch == 'f' {
				i++
			}
			q := code[i]
			if i+2 < n && code[i+1] == q && code[i+2] == q {
				i += 3
				for i < n {
					if code[i] == '\\' && i+1 < n {
						i += 2
						continue
					}
					if i+2 < n && code[i] == q && code[i+1] == q && code[i+2] == q {
						extra := 0
						for extra < 2 && i+3+extra < n && code[i+3+extra] == q {
							extra++
						}
						i += 3 + extra
						break
					}
					i++
				}
				b.WriteString(code[start:i])
				continue
			}
			i++
			for i < n && code[i] != q {
				if code[i] == '\\' && i+1 < n {
					i += 2
				} else {
					i++
				}
			}
			if i < n {
				i++
			}
			b.WriteString(code[start:i])
			continue
		}

		// Collapse horizontal whitespace to a single space.
		if ch == ' ' || ch == '\t' {
			for i < n && (code[i] == ' ' || code[i] == '\t') {
				i++
			}
			// Suppress space before `,`, `)`, `]`, `}`.
			if i < n && (code[i] == ',' || code[i] == ')' || code[i] == ']' || code[i] == '}') {
				continue
			}
			// Suppress space right after `(`, `[`, `{`.
			cur := b.String()
			if len(cur) > 0 {
				prev := cur[len(cur)-1]
				if prev == '(' || prev == '[' || prev == '{' {
					continue
				}
			}
			b.WriteByte(' ')
			continue
		}

		// Three-character operator `<=>` must be matched before `=>`.
		if i+2 < n && code[i:i+3] == "<=>" {
			cur := b.String()
			if len(cur) > 0 && cur[len(cur)-1] != ' ' {
				b.WriteByte(' ')
			}
			b.WriteString("<=>")
			i += 3
			for i < n && (code[i] == ' ' || code[i] == '\t') {
				i++
			}
			if i < n {
				b.WriteByte(' ')
			}
			continue
		}

		// Two-character arrows / pipe: `->`, `=>`, `|>` always have single spaces around them.
		if i+1 < n {
			two := code[i : i+2]
			if two == "->" || two == "=>" || two == "|>" {
				cur := b.String()
				if len(cur) > 0 && cur[len(cur)-1] != ' ' {
					b.WriteByte(' ')
				}
				b.WriteString(two)
				i += 2
				for i < n && (code[i] == ' ' || code[i] == '\t') {
					i++
				}
				if i < n {
					b.WriteByte(' ')
				}
				continue
			}
		}

		// Comma: never preceded by space, followed by a single space unless at EOL or before closer.
		if ch == ',' {
			b.WriteByte(',')
			i++
			for i < n && (code[i] == ' ' || code[i] == '\t') {
				i++
			}
			if i < n && code[i] != ')' && code[i] != ']' && code[i] != '}' {
				b.WriteByte(' ')
			}
			continue
		}

		b.WriteByte(ch)
		i++
	}
	if keepTrailingWS {
		return b.String()
	}
	return strings.TrimRight(b.String(), " \t")
}

func tokensEquivalent(a, b []lexer.Token) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i].Kind != b[i].Kind || a[i].Text != b[i].Text {
			return false
		}
	}
	return true
}
