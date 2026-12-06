#!/usr/bin/env bash
set -euo pipefail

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

revision=$(git rev-parse --verify HEAD)
archive=rwd-build-linux-x86_64.tar.gz
url="https://github.com/yescallop/rwd/releases/download/snapshot-$revision"
cache_dir=$(mktemp -d)
trap 'rm -rf -- "$cache_dir"' EXIT
for file in "$archive.sha256" "$archive"; do
  if ! curl --fail --silent --show-error --location --proto '=https' --proto-redir '=https' \
      --retry 3 --output "$cache_dir/$file" "$url/$file"; then
    echo "Could not download the Lean cache for $revision. Run lake -q --wfail build locally." >&2
    exit 1
  fi
done

digest=$(cat "$cache_dir/$archive.sha256")
if [[ ! "$digest" =~ ^[a-f0-9]{64}$ ]] ||
    ! printf '%s  %s\n' "$digest" "$cache_dir/$archive" | sha256sum --check --status; then
  echo "The Lean cache checksum failed for $revision." >&2
  exit 1
fi

"$lake" -q unpack "$cache_dir/$archive"
"$lake" -q --no-build --wfail build
echo "Restored the Lean cache for $revision."
