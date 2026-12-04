#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/pointfree-wasm.XXXXXX")
out=$(cd "$out" && pwd -P)
printf 'Comparison build directory %s\n' "$out"

wat2wasm "$here/../typechecker.wat" -o "$out/typechecker.wasm"
wasm-validate "$out/typechecker.wasm"
node "$here/verify.mjs" "$out/typechecker.wasm"

TMPDIR="$out" bash "$here/check.sh" --kernel-only
kernel=("$out"/pointfree-check.*/pointfree.jar)
collections="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/org/jetbrains/kotlinx/kotlinx-collections-immutable-jvm/0.4.0/kotlinx-collections-immutable-jvm-0.4.0.jar"
if [[ ! -f $collections ]]; then
    collections="$(dirname "${kernel[0]}")/kotlinx-collections-immutable-jvm.jar"
fi
classpath="${kernel[0]}:$collections"
"${KOTLINC:-kotlinc}" -Werror -cp "$classpath" "$here/WasmFixtures.kt" "$here/Compare.kt" -d "$out/comparison.jar"
"${JAVA_HOME:+$JAVA_HOME/bin/}java" -cp "$out/comparison.jar:$classpath" ptsrk.pointfree.typechecker.CompareKt |
    node --wasm-max-mem-pages=2 "$here/compare.mjs" "$out/typechecker.wasm"
