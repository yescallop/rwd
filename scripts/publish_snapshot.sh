#!/usr/bin/env bash
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: bash scripts/publish_snapshot.sh --prepare NEW_DIRECTORY
       bash scripts/publish_snapshot.sh --publish
       bash scripts/publish_snapshot.sh --release vX.Y.Z [--title TITLE] [--notes-file PATH]

Verify the current commit using its local Linux x86-64 Lean build and
package the build archive, verified paper PDF, and SHA-256 digests.
  --prepare   Write release assets to a new local directory only.
  --publish   Publish a commit-keyed GitHub prerelease (`snapshot-<sha>`).
  --release   Create/verify an annotated `vX.Y.Z` tag and publish a full GitHub release (`--latest`).
EOF
}

die() {
  echo "$*" >&2
  exit 1
}

mode=""
destination=""
release_tag=""
release_title=""
release_notes_file=""

case "${1:-}" in
  --help|-h) usage; exit ;;
  --prepare)
    [[ $# == 2 && -n "$2" ]] || die 'Supply a new output directory.'
    mode=--prepare
    destination=$(realpath -m -- "$2")
    [[ ! -e "$destination" ]] || die "Output directory already exists: $destination"
    ;;
  --publish)
    [[ $# == 1 ]] || die '--publish takes no arguments.'
    mode=--publish
    ;;
  --release)
    [[ $# -ge 2 && -n "${2:-}" ]] || die 'Supply a semantic version tag (e.g. v1.0.0).'
    mode=--release
    release_tag=$2
    [[ "$release_tag" =~ ^v[0-9]+\.[0-9]+\.[0-9]+$ ]] ||
      die "Release tag must match vMAJOR.MINOR.PATCH: $release_tag"
    shift 2
    while [[ $# -gt 0 ]]; do
      case "$1" in
        --title)
          [[ $# -ge 2 && -n "$2" ]] || die '--title requires a value.'
          release_title=$2
          shift 2
          ;;
        --notes-file)
          [[ $# -ge 2 && -n "$2" ]] || die '--notes-file requires a path.'
          release_notes_file=$(realpath -e -- "$2") || die "Notes file not found: $2"
          [[ -f "$release_notes_file" ]] || die "Notes path is not a regular file: $2"
          shift 2
          ;;
        *)
          die "Unknown option for --release: $1"
          ;;
      esac
    done
    ;;
  *) usage >&2; exit 2 ;;
esac

cd "$(dirname "${BASH_SOURCE[0]}")/.."
[[ "$(uname -s)" == Linux && "$(uname -m)" == x86_64 ]] ||
  die 'Published builds require Linux x86-64.'

repo=yescallop/rwd
remote="https://github.com/$repo.git"
revision=$(git rev-parse --verify HEAD)
if [[ "$mode" == --release ]]; then
  tag="$release_tag"
  title="${release_title:-$tag}"
else
  tag="snapshot-$revision"
  title="RWD snapshot ${revision:0:7} · Paper and Lean build"
fi
archive=rwd-build-linux-x86_64.tar.gz
build=.lake/build
inputs=(Rwd.lean Rwd lean-toolchain lakefile.toml lake-manifest.json paper/rwd.tex)

check_sources() {
  [[ "$(git rev-parse --verify HEAD)" == "$revision" ]] || die 'HEAD changed during preparation.'
  git diff --quiet "$revision" -- "${inputs[@]}" ||
    die 'Lean or paper sources differ from the target commit.'
  [[ -z "$(git ls-files --others --exclude-standard -- Rwd.lean Rwd)" ]] ||
    die 'Remove untracked files from the Lean source directory before packaging.'
  if [[ "$mode" == --release ]]; then
    git diff --quiet "$revision" || die 'Working tree has unstaged modifications to tracked files.'
    git diff --cached --quiet "$revision" || die 'Index has staged uncommitted changes.'
  fi
}

check_sources
if [[ "$mode" == --publish || "$mode" == --release ]]; then
  if lookup=$(gh api "repos/$repo/releases/tags/$tag" --jq .tag_name 2>&1); then
    die "A release already exists for $tag."
  elif [[ "$lookup" != *'(HTTP 404)'* ]]; then
    die "Could not check GitHub for an existing release for $tag."
  fi
  [[ "$(gh api "repos/$repo/git/commits/$revision" --jq .sha)" == "$revision" ]] ||
    die "Push $revision to $repo before publishing."
fi

if [[ "$mode" == --release ]]; then
  if git rev-parse -q --verify "refs/tags/$tag" >/dev/null; then
    local_target=$(git rev-parse "$tag^{commit}")
    [[ "$local_target" == "$revision" ]] ||
      die "Local tag $tag points at $local_target instead of $revision."
  fi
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
sha256sum "$scratch/rwd.pdf" | cut -d ' ' -f 1 > "$scratch/rwd.pdf.sha256"
check_sources

assets=(
  "$scratch/rwd.pdf"
  "$scratch/rwd.pdf.sha256"
  "$scratch/$archive"
  "$scratch/$archive.sha256"
)
if [[ "$mode" == --prepare ]]; then
  mkdir -- "$destination"
  mv -- "${assets[@]}" "$destination/"
  echo "Prepared $tag in $destination."
  exit
fi

tag_refs=$(git ls-remote "$remote" "refs/tags/$tag" "refs/tags/$tag^{}")
if [[ -z "$tag_refs" ]]; then
  if [[ "$mode" == --release ]]; then
    if ! git rev-parse -q --verify "refs/tags/$tag" >/dev/null; then
      git tag -a "$tag" -m "$title" "$revision"
    fi
    git push "$remote" "refs/tags/$tag"
  else
    git push "$remote" "$revision:refs/tags/$tag"
  fi
else
  tag_revision=$(awk '/\^\{\}$/ { peeled = $1 } !sha { sha = $1 }
    END { print (peeled ? peeled : sha) }' <<< "$tag_refs")
  [[ "$tag_revision" == "$revision" ]] || die "$tag points at $tag_revision on GitHub."
fi

if [[ "$mode" == --release ]]; then
  if [[ -n "$release_notes_file" ]]; then
    notes_arg="$release_notes_file"
  else
    {
      printf 'Verified companion paper and prebuilt Linux x86-64 Lean artifacts for `%s` (commit `%s`).\n\n' "$tag" "$revision"
      cat <<'EOF'
To verify locally from source or restore the Linux x86-64 build cache, check out this tag, install the pinned Lean toolchain, and run:

```bash
lake -q exe cache get
bash scripts/restore_lean_cache.sh
python3 scripts/check.py
```
EOF
    } > "$scratch/release-notes.md"
    notes_arg="$scratch/release-notes.md"
  fi
  gh release create "$tag" "${assets[@]}" --repo "$repo" --verify-tag \
    --latest --title "$title" --notes-file "$notes_arg"
else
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
    --title "$title" \
    --notes-file "$scratch/release-notes.md"
fi
