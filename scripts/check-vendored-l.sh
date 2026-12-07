#!/bin/sh
# Check that the vendored definitions of L (backends/lean/Aeneas/Deep/L/) are those of con-agua
# at the pinned commit, up to the module paths (see Aeneas/Deep/L/VENDORED.md).
# Usage: sh scripts/check-vendored-l.sh [path-to-a-con-agua-clone]
# Without a clone, the files are fetched from GitHub.
set -e
sha=3ae9fec6724116a4518288cd1a721d4455cf34eb
here=$(cd "$(dirname "$0")/.." && pwd)
tmp=$(mktemp -d)
status=0
# the upstream path of a vendored file
up() { case "$1" in Ser) echo "ConAgua/E2E/Ser.lean";; *) echo "ConAgua/L/$1.lean";; esac; }
for f in Syntax Semantics Ser; do
  if [ -n "$1" ]; then
    git -C "$1" show "$sha:$(up $f)" > "$tmp/$f.upstream"
  else
    curl -fsSL "https://raw.githubusercontent.com/leanprover/con-agua/$sha/$(up $f)" > "$tmp/$f.upstream"
  fi
  sed 's/^public import ConAgua\.L\./public import Aeneas.Deep.L./' "$tmp/$f.upstream" > "$tmp/$f.expected"
  if diff -u "$tmp/$f.expected" "$here/backends/lean/Aeneas/Deep/L/$f.lean"; then
    echo "ok   Aeneas/Deep/L/$f.lean matches con-agua $sha"
  else
    echo "FAIL Aeneas/Deep/L/$f.lean differs from con-agua $sha"; status=1
  fi
done
rm -rf "$tmp"
exit $status
