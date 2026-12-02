#!/usr/bin/env bash
# Derive the Anima build version from git history and print version metadata or
# -ldflags for `go build`.
#
#   ./scripts/version.sh            prints `anima <version> (...)`
#   ./scripts/version.sh --version  prints just `<version>`
#   ./scripts/version.sh --base     prints `vMAJOR.MINOR.PATCH`
#   ./scripts/version.sh --ldflags  prints `-X ...` flags for `go build`
#
# Requires a full clone (fetch-depth: 0 in CI) so tag/commit counts are exact.

set -euo pipefail

package="github.com/xiongnemo/anima/internal/version"

# Select the nearest exact vMAJOR.MINOR.PATCH tag merged into HEAD (prerelease
# tags containing '-' are ignored). On an exact tag push pointing at HEAD,
# prefer GITHUB_REF_NAME directly so co-located tags cannot shadow it.
head_sha=$(git rev-parse HEAD 2>/dev/null || echo "")
tag=""
commits=""

if [ "${GITHUB_REF_TYPE:-}" = "tag" ] && [[ "${GITHUB_REF_NAME:-}" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]]; then
  tag_sha=$(git rev-parse --verify "refs/tags/${GITHUB_REF_NAME}^{commit}" 2>/dev/null || true)
  if [ -n "$tag_sha" ] && [ "$tag_sha" = "$head_sha" ]; then
    tag="${GITHUB_REF_NAME}"
    commits=0
  fi
fi

if [ -z "$tag" ]; then
  best_tag=""
  best_count=""
  while IFS= read -r candidate; do
    [[ "$candidate" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] || continue
    count=$(git rev-list --count "${candidate}..HEAD" 2>/dev/null || true)
    [[ "$count" =~ ^[0-9]+$ ]] || continue
    if [ -z "$best_count" ] || [ "$count" -lt "$best_count" ]; then
      best_tag="$candidate"
      best_count="$count"
    fi
  done < <(git tag --merged HEAD --sort=-v:refname --list 'v*' 2>/dev/null || true)
  tag="$best_tag"
  commits="$best_count"
fi

if [ -n "$tag" ]; then
  IFS='.' read -r maj min pat <<< "${tag#v}"
  base="v${maj}.${min}.$((pat + commits))"
else
  commits=$(git rev-list --count HEAD 2>/dev/null || echo 0)
  base="v0.0.$((1 + commits))"
fi

if [ "${1:-}" = "--base" ]; then
  printf '%s\n' "$base"
  exit 0
fi

branch="${GITHUB_HEAD_REF:-}"
if [ -z "$branch" ] && [ "${GITHUB_REF_TYPE:-}" != "tag" ]; then
  branch="${GITHUB_REF_NAME:-}"
fi
if [ -z "$branch" ]; then
  branch=$(git rev-parse --abbrev-ref HEAD 2>/dev/null || echo "")
fi
if [ -z "$branch" ] || [ "$branch" = "HEAD" ]; then
  if [ "${GITHUB_REF_TYPE:-}" = "tag" ]; then
    branch="release"
  else
    branch="detached"
  fi
fi

commit=$(git rev-parse HEAD 2>/dev/null || echo "")

dirty=false
if [ -n "$(git status --porcelain 2>/dev/null)" ]; then
  dirty=true
fi

if [ "${REHEARSE_RELEASE:-false}" = "true" ]; then
  if [ "$dirty" = "true" ]; then
    echo "a rehearsed release must be built from a clean tree" >&2
    exit 1
  fi
  tag="$base"
  commits=0
  branch="release"
fi

ldflags=$(printf -- '-X %s.tag=%s -X %s.commitsSinceTag=%s -X %s.branch=%s -X %s.commit=%s -X %s.dirty=%s' \
  "$package" "$tag" \
  "$package" "$commits" \
  "$package" "$branch" \
  "$package" "$commit" \
  "$package" "$dirty")

if [ "${1:-}" = "--ldflags" ]; then
  printf '%s\n' "$ldflags"
  exit 0
fi

output=$(go run -ldflags "$ldflags" ./cmd/anima --version)
line=${output%%$'\n'*}

if [ "${1:-}" = "--version" ]; then
  printf '%s\n' "$line" | awk '{print $2}'
  exit 0
fi

printf '%s\n' "$line"
