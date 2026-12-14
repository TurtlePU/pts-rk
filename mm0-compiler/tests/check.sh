#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")/.." && pwd)
out=$(mktemp -d "${TMPDIR:-/tmp}/ptsrk-mm0-compiler.XXXXXX")
echo "Build directory: $out"
if [[ -n ${MM0_SOURCE:-} && -z ${EXPLICIT_CHECKER_JAR:-} && ! -f "$here/../explicit/_build/kernels/kernels.jar" ]]; then
  bash "$here/../explicit/tools/build-kernels.sh" "$out/stock"
  export EXPLICIT_CHECKER_JAR="$out/stock/kernels.jar"
fi
bash "$here/build.sh" "$out"
"${KOTLINC:-kotlinc}" -Werror -cp "$out/compiler.jar" "$here/tests/Rows.kt" -d "$out/rows.jar"
"${MM0C:-mm0-c}" "$here/fixtures/projections.mmb" < "$here/fixtures/projections.mm0"
sed 's/first \(.*\) > \$ P \$;/first \1 > $ Q $;/' "$here/fixtures/projections.mm0" > "$out/incorrect.mm0"
if cmp -s "$out/incorrect.mm0" "$here/fixtures/projections.mm0"; then exit 1; fi
status=0
"${MM0C:-mm0-c}" "$here/fixtures/projections.mmb" < "$out/incorrect.mm0" > "$out/negative-source.log" 2>&1 || status=$?
if [[ $status != 255 ]]; then
  echo "Expected MM0 source mismatch (255), got $status" >&2; exit 1
fi
node "$here/tests/check.mjs" "$out" "$here/fixtures"
node "$here/tests/milestone.mjs" "$out" "$here"
node "$here/tests/composition.mjs" "$out" "$here"
node "$here/tests/explicit.mjs" "$out"
node "$here/tests/chain-cuts.mjs" "$out"
node "$here/tests/ground-calls.mjs" "$out"
node "$here/tests/symbolic.mjs" "$out"
node "$here/tests/scoped.mjs" "$out"
node "$here/tests/conversion.mjs" "$out"
node "$here/tests/public-grammar.mjs" "$out"
node "$here/tests/release-cost.mjs" "$out"
node "$here/tests/binding.mjs" "$out" "$here"
node "$here/tests/dummy.mjs" "$out"
node "$here/tests/binding-calls.mjs" "$out" "$here"
node "$here/tests/local-definitions.mjs" "$out" "$here"
node "$here/tests/wide.mjs" "$out" "$here"
node "$here/tests/verification-limits.mjs" "$out" "$here"
if [[ -n ${MM0_SOURCE:-} ]]; then
  node "$here/tests/tutorial.mjs" "$out" "$here" "$MM0_SOURCE"
  node "$here/tests/peano.mjs" "$out" "$here" "$MM0_SOURCE"
  node "$here/tests/corpus.mjs" "$out" "$here" "$MM0_SOURCE"
  node "$here/tests/explicit-corpus.mjs" "$out" "$MM0_SOURCE"
fi
