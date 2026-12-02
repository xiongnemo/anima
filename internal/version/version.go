// Package version reports what this Anima binary was built from.
//
// Format:
//   - Exact clean semver tag: vMAJOR.MINOR.PATCH
//   - Otherwise:              vMAJOR.MINOR.PATCH-<branch>-<commit12>[-dirty]
//
// The patch number is the nearest exact semver tag's patch plus the commits
// since that tag (fallback base v0.0.1 when no exact tag exists yet).
// Prerelease tags containing '-' are never used as a base.
package version

import (
	"fmt"
	"runtime"
	"runtime/debug"
	"strconv"
	"strings"
)

// Injected with -ldflags -X at build/release time.
var (
	tag             string
	commitsSinceTag string
	branch          string
	commit          string
	dirty           string
)

const (
	fallbackBase = "v0.0.1"
	unknown      = "unknown"
	commitLength = 12
)

// Build holds the raw git inputs from which the version string is derived.
type Build struct {
	Tag             string
	CommitsSinceTag int
	Branch          string
	Commit          string
	Dirty           bool
}

// IsRelease reports whether this build is a clean checkout of an exact semver tag.
func (b Build) IsRelease() bool {
	return isExactSemverTag(b.Tag) && b.CommitsSinceTag == 0 && !b.Dirty
}

// BaseVersion returns the derived vMAJOR.MINOR.PATCH version (patch advanced by CommitsSinceTag).
func (b Build) BaseVersion() string {
	base := b.Tag
	if !isExactSemverTag(base) {
		base = fallbackBase
	}
	return advancePatch(base, b.CommitsSinceTag)
}

// String renders the full version string.
func (b Build) String() string {
	if b.IsRelease() {
		return b.Tag
	}
	ver := b.BaseVersion()

	name := sanitizeBranch(b.Branch)
	if name == "" {
		name = unknown
	}
	rev := shortCommit(b.Commit)
	if rev == "" {
		rev = unknown
	}

	rendered := ver + "-" + name + "-" + rev
	if b.Dirty {
		rendered += "-dirty"
	}
	return rendered
}

// Current reads -ldflags values and falls back to debug.ReadBuildInfo when absent.
func Current() Build {
	b := Build{
		Tag:             tag,
		CommitsSinceTag: atoi(commitsSinceTag),
		Branch:          branch,
		Commit:          commit,
		Dirty:           dirty == "true",
	}
	info, ok := debug.ReadBuildInfo()
	if !ok {
		return b
	}
	for _, s := range info.Settings {
		switch s.Key {
		case "vcs.revision":
			if b.Commit == "" {
				b.Commit = s.Value
			}
		case "vcs.modified":
			if dirty == "" {
				b.Dirty = s.Value == "true"
			}
		}
	}
	return b
}

// Describe returns the single-line output printed by `anima --version`.
func Describe() string {
	return fmt.Sprintf("anima %s (%s, %s/%s)", Current(), runtime.Version(), runtime.GOOS, runtime.GOARCH)
}

func isExactSemverTag(candidate string) bool {
	rest, found := strings.CutPrefix(candidate, "v")
	if !found {
		return false
	}
	parts := strings.Split(rest, ".")
	if len(parts) != 3 {
		return false
	}
	for _, p := range parts {
		if p == "" {
			return false
		}
		if _, err := strconv.ParseUint(p, 10, 64); err != nil {
			return false
		}
	}
	return true
}

func advancePatch(base string, commits int) string {
	parts := strings.Split(strings.TrimPrefix(base, "v"), ".")
	patch, err := strconv.Atoi(parts[2])
	if err != nil || commits < 0 {
		return base
	}
	return fmt.Sprintf("v%s.%s.%d", parts[0], parts[1], patch+commits)
}

func sanitizeBranch(name string) string {
	cleaned := strings.Map(func(r rune) rune {
		switch r {
		case '/', '\\', ' ', '\t', ':', '*', '?', '"', '<', '>', '|', '~', '^':
			return '-'
		}
		if r < 0x20 || r == 0x7f {
			return '-'
		}
		return r
	}, name)
	return strings.Trim(cleaned, "-")
}

func shortCommit(full string) string {
	if len(full) <= commitLength {
		return full
	}
	return full[:commitLength]
}

func atoi(text string) int {
	parsed, err := strconv.Atoi(text)
	if err != nil {
		return 0
	}
	return parsed
}
