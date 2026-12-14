#!/usr/bin/env bash
# Materialize the exact reference edition used by the differential tests.
set -euo pipefail
destination=${1:?supply an output directory}
root=$(cd "$(dirname "$0")/.." && pwd -P)
revision=a35625644ff2ba05814de22289125fcaf5abce12
tree="$revision:pointfree-typechecker/archive/66-scheme"
repo=${POINTFREE_DIR:-$root}
if local_root=$(git -C "$repo" rev-parse --show-toplevel 2>/dev/null) &&
    git -C "$local_root" cat-file -e "$tree" 2>/dev/null; then
    repo=$local_root
else
    cache=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-reference.XXXXXXXX")
    trap 'rm -rf "$cache"' EXIT
    git init --bare --quiet "$cache"
    git -C "$cache" fetch --quiet --depth=1 --no-tags https://github.com/akuklev/pts-rk.git "$revision"
    repo=$cache
fi
mkdir -p "$destination"
git -C "$repo" archive "$tree" | tar -xf - -C "$destination"
