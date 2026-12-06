#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: bash scripts/publish_snapshot.sh --prepare NEW_DIRECTORY
       bash scripts/publish_snapshot.sh --publish

Verify the current commit using its local Linux x86-64 Lean build and
package the build archive, its SHA-256 digest, and the verified paper PDF.
Only --publish creates a GitHub prerelease.
EOF
}

die() {
  echo "$*" >&2
  exit 1
}

case "${1:-}" in
  --help|-h) usage; exit ;;
  --prepare) [[ $# == 2 && -n "$2" ]] || die 'Supply a new output directory.' ;;
  --publish) [[ $# == 1 ]] || die '--publish takes no arguments.' ;;
  *) usage >&2; exit 2 ;;
esac

mode=$1
if [[ "$mode" == --prepare ]]; then
  destination=$(realpath -m -- "$2")
  [[ ! -e "$destination" ]] || die "Output directory already exists: $destination"
fi
cd "$(dirname "${BASH_SOURCE[0]}")/.."
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]] ||
  die 'Snapshots require a Linux x86-64 build.'

repo=yescallop/rwd
remote="https://github.com/$repo.git"
revision=$(git rev-parse --verify HEAD)
tag="snapshot-$revision"
archive=rwd-build-linux-x86_64.tar.gz
build=.lake/build
inputs=(Rwd.lean Rwd lean-toolchain lakefile.toml lake-manifest.json paper/rwd.tex)

check_sources() {
  [[ "$(git rev-parse --verify HEAD)" == "$revision" ]] || die 'HEAD changed during preparation.'
  git diff --quiet "$revision" -- "${inputs[@]}" ||
    die 'Lean or paper sources differ from the snapshot commit.'
  [[ -z "$(git ls-files --others --exclude-standard -- Rwd.lean Rwd)" ]] ||
    die 'Remove untracked files from the Lean source directory before packaging.'
}

check_sources
if [[ "$mode" == --publish ]]; then
  if lookup=$(gh api "repos/$repo/releases/tags/$tag" --jq .tag_name 2>&1); then
    die "A release already exists for $tag."
  elif [[ "$lookup" != *'(HTTP 404)'* ]]; then
    die "Could not check GitHub for an existing release for $tag."
  fi
  [[ "$(gh api "repos/$repo/git/commits/$revision" --jq .sha)" == "$revision" ]] ||
    die "Push $revision to $repo before publishing."
fi

if command -v lake >/dev/null 2>&1; then
  lake=$(command -v lake)
elif [[ -x "$HOME/.elan/bin/lake" ]]; then
  lake="$HOME/.elan/bin/lake"
  export PATH="$HOME/.elan/bin:$PATH"
else
  die 'lake not found on PATH or at ~/.elan/bin/lake.'
fi

"$lake" -q --no-build --wfail build ||
  die 'A current local Lean build is required. Fetch the Mathlib cache and build the project first.'

scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT
python3 scripts/check.py --paper-output "$scratch/rwd.pdf"
check_sources

# Lake unpack expects paths relative to the build directory. Select only
# artifacts of modules tracked at this revision, leaving stale modules behind.
git ls-tree -rz --name-only "$revision" -- Rwd.lean Rwd > "$scratch/sources"
shopt -s nullglob
while IFS= read -r -d '' source; do
  [[ "$source" == *.lean ]] || continue
  module=${source%.lean}
  [[ -f "$build/lib/lean/$module.olean" && -f "$build/lib/lean/$module.trace" ]] ||
    die "Missing build artifacts for $source."
  for file in "$build/lib/lean/$module".* "$build/ir/$module".*; do
    [[ -f "$file" && ! -L "$file" ]] || die "Unexpected build artifact: $file"
    printf '%s\0' "${file#"$build/"}"
  done
done < "$scratch/sources" > "$scratch/artifacts"
tar -czf "$scratch/$archive" -C "$build" --null --files-from="$scratch/artifacts"
sha256sum "$scratch/$archive" | cut -d ' ' -f 1 > "$scratch/$archive.sha256"
check_sources

assets=("$scratch/$archive" "$scratch/$archive.sha256" "$scratch/rwd.pdf")
if [[ "$mode" == --prepare ]]; then
  mkdir -- "$destination"
  mv -- "${assets[@]}" "$destination/"
  echo "Prepared $tag in $destination."
  exit
fi

tag_refs=$(git ls-remote "$remote" "refs/tags/$tag" "refs/tags/$tag^{}")
if [[ -z "$tag_refs" ]]; then
  git push "$remote" "$revision:refs/tags/$tag"
else
  tag_revision=$(awk '/\^\{\}$/ { peeled = $1 } !sha { sha = $1 }
    END { print (peeled ? peeled : sha) }' <<< "$tag_refs")
  [[ "$tag_revision" == "$revision" ]] || die "$tag points at $tag_revision on GitHub."
fi

{
  printf 'Companion paper and prebuilt Lean artifacts for commit `%s`.\n\n' "$revision"
  cat <<'EOF'
To restore the Linux x86-64 build, check out this commit, install the pinned
Lean toolchain, and run:

```bash
lake -q exe cache get
bash scripts/restore_lean_cache.sh
```
EOF
} > "$scratch/release-notes.md"

gh release create "$tag" "${assets[@]}" --repo "$repo" --verify-tag \
  --prerelease --latest=false \
  --title "RWD snapshot ${revision:0:7} · Paper and Lean build" \
  --notes-file "$scratch/release-notes.md"
