package pkg

import (
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strconv"
	"strings"
	"unicode"
)

const (
	ManifestFile = "anima.toml"
	LockFile     = "anima.lock"
	CacheDirName = ".anima"
)

// Manifest represents an anima.toml project file.
type Manifest struct {
	Package      PackageMeta        `json:"package"`
	Dependencies map[string]DepSpec `json:"dependencies,omitempty"`
	Workspace    WorkspaceMeta      `json:"workspace,omitempty"`
}

// PackageMeta describes the [package] section of anima.toml.
type PackageMeta struct {
	Name        string `json:"name"`
	Version     string `json:"version"`
	Entry       string `json:"entry,omitempty"`
	Lib         string `json:"lib,omitempty"`
	Description string `json:"description,omitempty"`
}

// DepSpec describes a single entry under [dependencies].
type DepSpec struct {
	Path   string `json:"path,omitempty"`
	Git    string `json:"git,omitempty"`
	Tag    string `json:"tag,omitempty"`
	Branch string `json:"branch,omitempty"`
	Rev    string `json:"rev,omitempty"`
}

// WorkspaceMeta describes the optional [workspace] section of anima.toml.
type WorkspaceMeta struct {
	Members []string `json:"members,omitempty"`
}

// EntryPath returns the configured entrypoint or the conventional default.
func (m *Manifest) EntryPath(rootDir string) string {
	if m.Package.Entry != "" {
		return filepath.Join(rootDir, filepath.FromSlash(m.Package.Entry))
	}
	for _, cand := range []string{"src/main.anm", "main.anm"} {
		p := filepath.Join(rootDir, filepath.FromSlash(cand))
		if _, err := os.Stat(p); err == nil {
			return p
		}
	}
	return filepath.Join(rootDir, "src", "main.anm")
}

// LibPath returns the configured library entrypoint or the conventional default.
func (m *Manifest) LibPath(rootDir string) string {
	if m.Package.Lib != "" {
		return filepath.Join(rootDir, filepath.FromSlash(m.Package.Lib))
	}
	candidates := []string{
		"src/lib.anm",
		"lib.anm",
	}
	if m.Package.Name != "" {
		candidates = append(candidates, "src/"+m.Package.Name+".anm", m.Package.Name+".anm")
	}
	if m.Package.Entry != "" {
		candidates = append(candidates, m.Package.Entry)
	}
	for _, cand := range candidates {
		p := filepath.Join(rootDir, filepath.FromSlash(cand))
		if _, err := os.Stat(p); err == nil {
			return p
		}
	}
	return ""
}

// FindManifest walks upward from startDir looking for anima.toml.
func FindManifest(startDir string) (manifestPath, rootDir string, found bool) {
	dir, err := filepath.Abs(startDir)
	if err != nil {
		return "", "", false
	}
	info, err := os.Stat(dir)
	if err == nil && !info.IsDir() {
		dir = filepath.Dir(dir)
	}
	for {
		cand := filepath.Join(dir, ManifestFile)
		if st, err := os.Stat(cand); err == nil && !st.IsDir() {
			return cand, dir, true
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", "", false
		}
		dir = parent
	}
}

// LoadManifest reads and parses an anima.toml file.
func LoadManifest(path string) (*Manifest, error) {
	raw, err := os.ReadFile(path)
	if err != nil {
		return nil, err
	}
	m, err := ParseManifest(raw)
	if err != nil {
		return nil, fmt.Errorf("%s: %w", path, err)
	}
	return m, nil
}

// ValidatePackageName checks that a package or dependency name is a valid Anima identifier-like name.
func ValidatePackageName(name string) error {
	if name == "" {
		return fmt.Errorf("package name cannot be empty")
	}
	if name == "std" {
		return fmt.Errorf("package name %q is reserved for the standard library", name)
	}
	for i, r := range name {
		if i == 0 {
			if !unicode.IsLetter(r) && r != '_' {
				return fmt.Errorf("invalid package name %q: must start with a letter or '_'", name)
			}
		} else {
			if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '-' {
				return fmt.Errorf("invalid package name %q: unexpected character %q", name, r)
			}
		}
	}
	return nil
}

// SanitizePackageName turns a directory name into a valid Anima package name.
func SanitizePackageName(raw string) string {
	raw = strings.TrimSpace(raw)
	var b strings.Builder
	for i, r := range raw {
		if unicode.IsLetter(r) || r == '_' || (i > 0 && unicode.IsDigit(r)) {
			b.WriteRune(unicode.ToLower(r))
		} else if i > 0 && (r == '-' || r == ' ' || r == '.') {
			b.WriteRune('_')
		}
	}
	out := strings.Trim(b.String(), "_")
	if out == "" || out == "std" {
		return "anima_app"
	}
	if unicode.IsDigit(rune(out[0])) {
		out = "pkg_" + out
	}
	return out
}

// ParseManifest parses the anima.toml subset (sections, strings, inline tables, string arrays).
func ParseManifest(data []byte) (*Manifest, error) {
	m := &Manifest{
		Dependencies: map[string]DepSpec{},
	}
	section := ""
	lines := strings.Split(strings.ReplaceAll(string(data), "\r\n", "\n"), "\n")

	for idx, rawLine := range lines {
		lineNo := idx + 1
		line := strings.TrimSpace(stripTOMLComment(rawLine))
		if line == "" {
			continue
		}
		if strings.HasPrefix(line, "[") && strings.HasSuffix(line, "]") {
			sec := strings.TrimSpace(line[1 : len(line)-1])
			if sec != "package" && sec != "dependencies" && sec != "workspace" {
				return nil, fmt.Errorf("line %d: unknown section [%s]", lineNo, sec)
			}
			section = sec
			continue
		}
		eq := strings.IndexByte(line, '=')
		if eq < 0 {
			return nil, fmt.Errorf("line %d: expected key = value", lineNo)
		}
		key := strings.TrimSpace(line[:eq])
		val := strings.TrimSpace(line[eq+1:])
		if key == "" {
			return nil, fmt.Errorf("line %d: empty key", lineNo)
		}

		switch section {
		case "package":
			s, err := parseTOMLString(val)
			if err != nil {
				return nil, fmt.Errorf("line %d: %s: %w", lineNo, key, err)
			}
			switch key {
			case "name":
				m.Package.Name = s
			case "version":
				m.Package.Version = s
			case "entry":
				m.Package.Entry = s
			case "lib":
				m.Package.Lib = s
			case "description":
				m.Package.Description = s
			default:
				return nil, fmt.Errorf("line %d: unknown [package] key %q", lineNo, key)
			}

		case "dependencies":
			if err := ValidatePackageName(key); err != nil {
				return nil, fmt.Errorf("line %d: %w", lineNo, err)
			}
			dep, err := parseDepSpec(val)
			if err != nil {
				return nil, fmt.Errorf("line %d: dependency %q: %w", lineNo, key, err)
			}
			m.Dependencies[key] = dep

		case "workspace":
			switch key {
			case "members":
				arr, err := parseTOMLStringArray(val)
				if err != nil {
					return nil, fmt.Errorf("line %d: members: %w", lineNo, err)
				}
				m.Workspace.Members = arr
			default:
				return nil, fmt.Errorf("line %d: unknown [workspace] key %q", lineNo, key)
			}

		default:
			return nil, fmt.Errorf("line %d: key %q outside of a [section]", lineNo, key)
		}
	}

	if m.Package.Name != "" {
		if err := ValidatePackageName(m.Package.Name); err != nil {
			return nil, err
		}
	} else if len(m.Workspace.Members) == 0 {
		return nil, fmt.Errorf("[package].name is required")
	}
	if m.Package.Version == "" && m.Package.Name != "" {
		m.Package.Version = "0.1.0"
	}
	return m, nil
}

// RenderManifest formats a Manifest as canonical anima.toml text.
func RenderManifest(m *Manifest) string {
	var b strings.Builder
	if m.Package.Name != "" {
		b.WriteString("[package]\n")
		fmt.Fprintf(&b, "name = %s\n", strconv.Quote(m.Package.Name))
		ver := m.Package.Version
		if ver == "" {
			ver = "0.1.0"
		}
		fmt.Fprintf(&b, "version = %s\n", strconv.Quote(ver))
		if m.Package.Entry != "" {
			fmt.Fprintf(&b, "entry = %s\n", strconv.Quote(m.Package.Entry))
		}
		if m.Package.Lib != "" {
			fmt.Fprintf(&b, "lib = %s\n", strconv.Quote(m.Package.Lib))
		}
		if m.Package.Description != "" {
			fmt.Fprintf(&b, "description = %s\n", strconv.Quote(m.Package.Description))
		}
	}
	if len(m.Workspace.Members) > 0 {
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		b.WriteString("[workspace]\nmembers = [")
		for i, mem := range m.Workspace.Members {
			if i > 0 {
				b.WriteString(", ")
			}
			b.WriteString(strconv.Quote(mem))
		}
		b.WriteString("]\n")
	}
	if len(m.Dependencies) > 0 {
		if b.Len() > 0 {
			b.WriteByte('\n')
		}
		b.WriteString("[dependencies]\n")
		names := make([]string, 0, len(m.Dependencies))
		for k := range m.Dependencies {
			names = append(names, k)
		}
		sort.Strings(names)
		for _, k := range names {
			d := m.Dependencies[k]
			var parts []string
			if d.Path != "" {
				parts = append(parts, fmt.Sprintf("path = %s", strconv.Quote(d.Path)))
			}
			if d.Git != "" {
				parts = append(parts, fmt.Sprintf("git = %s", strconv.Quote(d.Git)))
			}
			if d.Tag != "" {
				parts = append(parts, fmt.Sprintf("tag = %s", strconv.Quote(d.Tag)))
			}
			if d.Branch != "" {
				parts = append(parts, fmt.Sprintf("branch = %s", strconv.Quote(d.Branch)))
			}
			if d.Rev != "" {
				parts = append(parts, fmt.Sprintf("rev = %s", strconv.Quote(d.Rev)))
			}
			fmt.Fprintf(&b, "%s = { %s }\n", k, strings.Join(parts, ", "))
		}
	}
	return b.String()
}

// WriteManifest writes a Manifest to disk.
func WriteManifest(path string, m *Manifest) error {
	return os.WriteFile(path, []byte(RenderManifest(m)), 0644)
}

func parseDepSpec(val string) (DepSpec, error) {
	if !strings.HasPrefix(val, "{") || !strings.HasSuffix(val, "}") {
		return DepSpec{}, fmt.Errorf("expected inline table { path = \"...\" } or { git = \"...\" }")
	}
	inner := strings.TrimSpace(val[1 : len(val)-1])
	if inner == "" {
		return DepSpec{}, fmt.Errorf("empty dependency specification")
	}
	pairs, err := splitTOMLComma(inner)
	if err != nil {
		return DepSpec{}, err
	}
	var dep DepSpec
	for _, p := range pairs {
		p = strings.TrimSpace(p)
		if p == "" {
			continue
		}
		eq := strings.IndexByte(p, '=')
		if eq < 0 {
			return DepSpec{}, fmt.Errorf("expected key = value in %q", p)
		}
		k := strings.TrimSpace(p[:eq])
		v, err := parseTOMLString(strings.TrimSpace(p[eq+1:]))
		if err != nil {
			return DepSpec{}, fmt.Errorf("%s: %w", k, err)
		}
		switch k {
		case "path":
			dep.Path = v
		case "git":
			dep.Git = v
		case "tag":
			dep.Tag = v
		case "branch":
			dep.Branch = v
		case "rev":
			dep.Rev = v
		default:
			return DepSpec{}, fmt.Errorf("unknown dependency field %q", k)
		}
	}
	if dep.Path == "" && dep.Git == "" {
		return DepSpec{}, fmt.Errorf("dependency must specify either 'path' or 'git'")
	}
	if dep.Path != "" && dep.Git != "" {
		return DepSpec{}, fmt.Errorf("dependency cannot specify both 'path' and 'git'")
	}
	refs := 0
	for _, ref := range []string{dep.Tag, dep.Branch, dep.Rev} {
		if ref != "" {
			refs++
		}
	}
	if refs > 1 || (dep.Path != "" && refs != 0) {
		return DepSpec{}, fmt.Errorf("only git dependencies can specify a single tag, branch, or rev")
	}
	return dep, nil
}

func stripTOMLComment(line string) string {
	inDouble := false
	inSingle := false
	escaped := false
	for i := 0; i < len(line); i++ {
		ch := line[i]
		if escaped {
			escaped = false
			continue
		}
		if inDouble {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inDouble = false
			}
			continue
		}
		if inSingle {
			if ch == '\'' {
				inSingle = false
			}
			continue
		}
		if ch == '"' {
			inDouble = true
		} else if ch == '\'' {
			inSingle = true
		} else if ch == '#' {
			return line[:i]
		}
	}
	return line
}

func parseTOMLString(val string) (string, error) {
	if len(val) >= 2 && val[0] == '"' && val[len(val)-1] == '"' {
		return strconv.Unquote(val)
	}
	if len(val) >= 2 && val[0] == '\'' && val[len(val)-1] == '\'' {
		return val[1 : len(val)-1], nil
	}
	return "", fmt.Errorf("expected quoted string, got %q", val)
}

func parseTOMLStringArray(val string) ([]string, error) {
	if !strings.HasPrefix(val, "[") || !strings.HasSuffix(val, "]") {
		return nil, fmt.Errorf("expected array [...]")
	}
	inner := strings.TrimSpace(val[1 : len(val)-1])
	if inner == "" {
		return nil, nil
	}
	parts, err := splitTOMLComma(inner)
	if err != nil {
		return nil, err
	}
	out := make([]string, 0, len(parts))
	for _, p := range parts {
		p = strings.TrimSpace(p)
		if p == "" {
			continue
		}
		s, err := parseTOMLString(p)
		if err != nil {
			return nil, err
		}
		out = append(out, s)
	}
	return out, nil
}

func splitTOMLComma(s string) ([]string, error) {
	var out []string
	start := 0
	inDouble := false
	inSingle := false
	escaped := false
	for i := 0; i < len(s); i++ {
		ch := s[i]
		if escaped {
			escaped = false
			continue
		}
		if inDouble {
			if ch == '\\' {
				escaped = true
			} else if ch == '"' {
				inDouble = false
			}
			continue
		}
		if inSingle {
			if ch == '\'' {
				inSingle = false
			}
			continue
		}
		if ch == '"' {
			inDouble = true
		} else if ch == '\'' {
			inSingle = true
		} else if ch == ',' {
			out = append(out, s[start:i])
			start = i + 1
		}
	}
	if inDouble || inSingle {
		return nil, fmt.Errorf("unterminated string")
	}
	out = append(out, s[start:])
	return out, nil
}
