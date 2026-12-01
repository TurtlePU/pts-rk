#!/usr/bin/env bash
set -euo pipefail
if (( $# > 1 )) || [[ -n "${1:-}" && $1 != --kernel-only ]]; then
    echo "Usage: bash check.sh [--kernel-only]" >&2
    exit 2
fi
here=$(cd "$(dirname "$0")" && pwd -P)
out=$(mktemp -d "${TMPDIR:-/tmp}/pointfree-check.XXXXXX")
out=$(cd "$out" && pwd -P)
printf 'Verification directory %s\n' "$out"
goals=KotlinCatalogue.v
python3 "$here/literate.py" --jvm "$out"
compiler=$(command -v "${KOTLINC:-kotlinc}")
compiler_lib=$(python3 -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).resolve().parents[1] / "lib")' "$compiler")
java="${JAVA_HOME:+$JAVA_HOME/bin/}java"
cd "$out"
jar() {
    local group=$1 name=$2 version=$3
    local path="$group/$name/$version/$name-$version.jar"
    local cached="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/$path"
    if [[ -f "$cached" ]]; then
        printf '%s\n' "$cached"
    else
        curl -fsSLo "$name.jar" "https://repo.maven.apache.org/maven2/$path" || return
        printf '%s\n' "$out/$name.jar"
    fi
}
junit=$(jar junit junit 4.13.2)
hamcrest=$(jar org/hamcrest hamcrest-core 1.3)
collections=$(jar org/jetbrains/kotlinx kotlinx-collections-immutable-jvm 0.4.0)
okio=$(jar com/squareup/okio okio-jvm 3.16.0)
testcp="$compiler_lib/kotlin-test.jar:$compiler_lib/kotlin-test-junit.jar:$junit:$hamcrest:$collections:$okio"
"$compiler" -Werror -cp "$testcp" jvm/typechecker.kt jvm/helpers.kt jvm/runtime/LiterateImmutable.kt -include-runtime -d pointfree.jar
"$java" -cp "pointfree.jar:$testcp" org.junit.runner.JUnitCore \
    ptsrk.pointfree.typechecker.TypecheckerTest ptsrk.pointfree.typechecker.JudgementTest ptsrk.pointfree.typechecker.CatalogueTest
if [[ ${1:-} != --kernel-only ]]; then
    "$java" -Xmx24m -cp "pointfree.jar:$testcp" org.junit.runner.JUnitCore ptsrk.pointfree.typechecker.HelpersTest
fi
"$java" -cp "pointfree.jar:$testcp" ptsrk.pointfree.typechecker.HelpersKt > "$goals"
if [[ -n "${PTSRK_ROCQ_THEORIES:-}" ]]; then
    lib=$PTSRK_ROCQ_THEORIES
    "${ROCQ:-rocq}" compile -q -Q "$lib" PTSrk -Q "$lib/CombinatoryLogic-rk" PTSrk.Combinatory \
        -Q "$lib/Interpretation_of_R" Interpretation_of_R \
        -Q "$lib/NormalizationComplexity" PTSrk.NormalizationComplexity "$goals"
    printf 'Rocq checked %s subject/type pairs.\n' "$(grep -c '^Goal ' "$goals")"
fi
