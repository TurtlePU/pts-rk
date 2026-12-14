#!/usr/bin/env bash
set -euo pipefail
case "$#-${1:-}" in
    0-|1---kernel-only|2---vectors) ;;
    *) echo 'Usage: bash etc/check.sh [--kernel-only | --vectors FILE]' >&2; exit 2 ;;
esac
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/normsubst-check.XXXXXX")
printf 'Verification directory %s\n' "$out"
python3 "$here/literate.py" --extract "$out/published"
cmp "$here/typechecker.kt" "$out/published/typechecker.kt"
cmp "$here/../typechecker.wat" "$out/published/typechecker.wat"
python3 "$here/literate.py" --jvm "$out/jvm"
compiler=$(command -v "${KOTLINC:-kotlinc}")
lib=$(python3 -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).resolve().parents[1] / "lib")' "$compiler")
java="${JAVA_HOME:+$JAVA_HOME/bin/}java"
jar() {
    local group=$1 name=$2 version=$3 path cached
    path="$group/$name/$version/$name-$version.jar"
    cached="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/$path"
    if [[ -f $cached ]]; then
        printf '%s\n' "$cached"
    else
        curl -fsSLo "$out/$name.jar" "https://repo.maven.apache.org/maven2/$path" || return
        printf '%s\n' "$out/$name.jar"
    fi
}
collections=$(jar org/jetbrains/kotlinx kotlinx-collections-immutable-jvm 0.4.0)
junit=$(jar junit junit 4.13.2)
hamcrest=$(jar org/hamcrest hamcrest-core 1.3)
cp="$lib/kotlin-stdlib.jar:$lib/kotlin-test.jar:$lib/kotlin-test-junit.jar:$junit:$hamcrest:$collections"
"$compiler" -Werror -cp "$collections" "$out/jvm/runtime/LiterateImmutable.kt" -d "$out/runtime.jar"
cp="$cp:$out/runtime.jar"
"$compiler" -Werror -cp "$cp" "$out/jvm/typechecker.kt" "$here/helpers.kt" -d "$out/normsubst.jar"
suite=ptsrk.normsubst.typechecker
"$java" -cp "$cp:$out/normsubst.jar" org.junit.runner.JUnitCore "$suite.TypecheckerTest" "$suite.HelpersTest"
if [[ -n ${PTSRK_ROCQ_THEORIES:-} ]]; then
    theories=$(cd "$PTSRK_ROCQ_THEORIES" && pwd -P)
    cp "$here/KernelExamples.v" "$out/"
    (cd "$out" && "${ROCQ:-rocq}" compile -q -Q "$theories" PTSrk KernelExamples.v)
fi
if [[ ${1:-} == --kernel-only ]]; then exit 0; fi

reference=${POINTFREE_REFERENCE:-$out/66-scheme}
if [[ -z ${POINTFREE_REFERENCE:-} ]]; then
    bash "$here/../../tools/pointfree-reference.sh" "$reference"
fi
python3 "$reference/etc/literate.py" --jvm "$out/reference"
okio=$(jar com/squareup/okio okio-jvm 3.16.0)
cp="$cp:$okio"
"$compiler" -Werror -cp "$cp" "$out/reference/jvm/typechecker.kt" "$out/reference/jvm/helpers.kt" \
    "$reference/etc/WasmFixtures.kt" -d "$out/reference.jar"
cp="$cp:$out/normsubst.jar:$out/reference.jar"
"$compiler" -Werror -cp "$cp" "$here/Compare.kt" -d "$out/comparison.jar"
cp="$cp:$out/comparison.jar"
if [[ ${1:-} == --vectors ]]; then
    "$java" -cp "$cp" "$suite.CompareKt" > "$2"
else
    "$java" -cp "$cp" org.junit.runner.JUnitCore "$suite.ComparisonTest"
fi
