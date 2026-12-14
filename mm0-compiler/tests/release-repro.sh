#!/usr/bin/env bash
set -euo pipefail
if (( $# < 2 || $# > 3 )); then
  echo 'Usage: bash release-repro.sh MM0_CHECKOUT OUTPUT_PARENT [REVISION]' >&2
  exit 2
fi
root=$(git -C "$(dirname "$0")" rev-parse --show-toplevel)
rev=$(git -C "$root" rev-parse --verify "${3:-HEAD}^{commit}")
mm0=$(cd "$1" && pwd -P)
mkdir -p "$2"
out=$(mktemp -d "$(cd "$2" && pwd -P)/mm0-repro.XXXXXXXX")
echo "Release evidence: $out"
unset EXPLICIT_CHECKER_JAR MM0_EXPLICIT_BACKEND
for copy in a b; do
  git clone --quiet --shared --no-checkout "$root" "$out/$copy"
  git -C "$out/$copy" checkout --quiet --detach "$rev"
  test -z "$(git -C "$out/$copy" status --porcelain)"
  zone=UTC
  if [[ $copy == b ]]; then zone=Pacific/Honolulu; fi
  TZ="$zone" node "$out/$copy/mm0-compiler/release/build.mjs" "$mm0" "$out/$copy-out"
  test -z "$(git -C "$out/$copy" status --porcelain)"
done
archives=("$out/a-out"/*.tar.gz)
[[ ${#archives[@]} == 1 && -f ${archives[0]} ]]
archive=$(basename "${archives[0]}")
cmp "$out/a-out/$archive" "$out/b-out/$archive"
mkdir "$out/extracted"
tar -xzf "$out/a-out/$archive" -C "$out/extracted"
bundle="$out/extracted/${archive%.tar.gz}"
node "$out/a/mm0-compiler/tests/release.mjs" "$bundle" "$mm0"
node "$bundle/mm0-compiler/release/build.mjs" "$mm0" "$out/rebuilt"
cmp "$out/a-out/$archive" "$out/rebuilt/$archive"
if [[ -f "$out/a/mm0-compiler/release/$archive" ]]; then
  cmp "$out/a/mm0-compiler/release/$archive" "$out/a-out/$archive"
fi
shasum -a 256 "$out/a-out/$archive" "$out/b-out/$archive" "$out/rebuilt/$archive"
