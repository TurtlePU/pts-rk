#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/handcompile.XXXXXX")
out=$(cd "$out" && pwd -P)
printf 'Comparison build directory %s\n' "$out"

python3 "$here/build.py" check
python3 "$here/build.py" extract "$out"
wat2wasm "$out/pointfree.wat" -o "$out/pointfree.wasm"
wasm-validate "$out/pointfree.wasm"
wat2wasm "$here/../wasm-port/hilbert.wat" -o "$out/parent.wasm"
node "$here/../wasm-port/verify.mjs" "$out/pointfree.wasm" "$out/parent.wasm"

TMPDIR="$out" bash "$here/../check.sh" --kernel-only
kernel=("$out"/pointfree-check.*/pointfree.jar)
collections="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/org/jetbrains/kotlinx/kotlinx-collections-immutable-jvm/0.4.0/kotlinx-collections-immutable-jvm-0.4.0.jar"
if [[ ! -f $collections ]]; then
    collections="$(dirname "${kernel[0]}")/kotlinx-collections-immutable-jvm.jar"
fi
classpath="${kernel[0]}:$collections"
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
python3 -m literate_kotlin.cli --jvm-records --extract-only -o "$out" "$here/HandCompile.lkt"
"${KOTLINC:-kotlinc}" -Werror -cp "$classpath" "$out/HandCompile.kt" "$here/Compare.kt" -d "$out/comparison.jar"
"${JAVA_HOME:+$JAVA_HOME/bin/}java" -cp "$out/comparison.jar:$classpath" ptsrk.pointfree.CompareKt |
    node --wasm-max-mem-pages=2 "$here/compare.mjs" "$out/pointfree.wasm"
