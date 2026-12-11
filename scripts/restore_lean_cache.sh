#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: bash scripts/restore_lean_cache.sh [TAG]

Download, checksum-verify, and unpack the published Linux x86-64 Lean build
cache matching HEAD. Without TAG, tries any `v*` release tag pointing at HEAD
first and falls back to `snapshot-<commit>`.
EOF
}

case "${1:-}" in
  --help|-h) usage; exit ;;
esac
if [[ $# -gt 1 ]]; then
  usage >&2
  exit 2
fi

cd "$(dirname "${BASH_SOURCE[0]}")/.."
if [[ "$(uname -s)" != Linux || "$(uname -m)" != x86_64 ]]; then
  echo 'The published Lean cache is for Linux x86-64. Run lake -q --wfail build locally.' >&2
  exit 1
fi

if command -v lake >/dev/null 2>&1; then
  lake=$(command -v lake)
elif [[ -x "$HOME/.elan/bin/lake" ]]; then
  lake="$HOME/.elan/bin/lake"
  export PATH="$HOME/.elan/bin:$PATH"
else
  echo 'lake not found on PATH or at ~/.elan/bin/lake.' >&2
  exit 1
fi

repo=yescallop/rwd
remote="https://github.com/$repo.git"
revision=$(git rev-parse --verify HEAD)
archive=rwd-build-linux-x86_64.tar.gz

candidates=()
if [[ $# -eq 1 ]]; then
  candidates+=("$1")
else
  while IFS= read -r t; do
    [[ -n "$t" ]] && candidates+=("$t")
  done < <(git tag --points-at HEAD 'v*' --sort=-v:refname)
  candidates+=("snapshot-$revision")
fi

cache_dir=$(mktemp -d)
trap 'rm -rf -- "$cache_dir"' EXIT

try_download() {
  local tag=$1
  local url="https://github.com/$repo/releases/download/$tag"
  if ! curl --fail --silent --location --proto '=https' --proto-redir '=https' \
      --retry 3 --output "$cache_dir/$archive.sha256" "$url/$archive.sha256"; then
    return 1
  fi
  curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
    --retry 3 --output "$cache_dir/$archive" "$url/$archive"
}

matched_tag=""
for tag in "${candidates[@]}"; do
  if try_download "$tag"; then
    matched_tag="$tag"
    break
  fi
done

if [[ -z "$matched_tag" && $# -eq 0 ]]; then
  # Support shallow/no-tags checkouts by looking up remote v* tags for HEAD.
  while IFS= read -r tag; do
    [[ -n "$tag" ]] || continue
    if try_download "$tag"; then
      matched_tag="$tag"
      break
    fi
  done < <(
    git ls-remote --tags "$remote" 'refs/tags/v*' 2>/dev/null |
      awk -v rev="$revision" '
        /\^\{\}$/ {
          name = $2; sub(/^refs\/tags\//, "", name); sub(/\^\{\}$/, "", name)
          peeled[name] = $1; next
        }
        {
          name = $2; sub(/^refs\/tags\//, "", name)
          direct[name] = $1
        }
        END {
          for (name in direct) {
            target = (name in peeled) ? peeled[name] : direct[name]
            if (target == rev) print name
          }
        }
      ' | sort -rV
  )
fi

if [[ -z "$matched_tag" ]]; then
  echo "Could not download the Lean cache for $revision. Run lake -q --wfail build locally." >&2
  exit 1
fi

digest=$(cat "$cache_dir/$archive.sha256")
if [[ ! "$digest" =~ ^[a-f0-9]{64}$ ]] ||
    ! printf '%s  %s\n' "$digest" "$cache_dir/$archive" | sha256sum --check --status; then
  echo "The Lean cache checksum failed for $revision ($matched_tag)." >&2
  exit 1
fi

"$lake" -q unpack "$cache_dir/$archive"
"$lake" -q --no-build --wfail build
echo "Restored the Lean cache for $revision ($matched_tag)."
