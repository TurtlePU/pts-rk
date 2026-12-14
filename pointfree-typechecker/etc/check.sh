#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
root=$(dirname "$here")
work=$(mktemp -d "${TMPDIR:-/tmp}/telescope-check.XXXXXX")
printf 'Verification directory %s\n' "$work"
reference="$work/66-scheme"
bash "$root/../tools/pointfree-reference.sh" "$reference"
python3 "$here/build.py" jvm "$work/jvm"
python3 "$here/build.py" extract "$work/extracted"
cmp "$work/extracted/typechecker.kt" "$here/typechecker.kt"
cmp "$work/extracted/typechecker.wat" "$root/typechecker.wat"
wat2wasm "$work/extracted/typechecker.wat" -o "$work/checker.wasm"
wasm-validate "$work/checker.wasm"
cmp "$work/checker.wasm" "$root/typechecker.wasm"
wat2wasm "$reference/typechecker.wat" -o "$work/reference.wasm"
node "$here/compare.mjs" "$work/reference.wasm" "$work/checker.wasm" "$work/cases.txt" "$work/rocq.tsv"

compiler=$(command -v "${KOTLINC:-kotlinc}")
lib=$(python3 -c 'from pathlib import Path; import sys; print(Path(sys.argv[1]).resolve().parents[1] / "lib")' "$compiler")
jar() {
    local group=$1 name=$2 version=$3
    local artifact="$group/$name/$version/$name-$version.jar"
    local cached="${MAVEN_REPO_LOCAL:-$HOME/.m2/repository}/$artifact"
    if [[ -f $cached ]]; then
        printf '%s\n' "$cached"
    else
        curl -fsSLo "$work/$name.jar" "https://repo.maven.apache.org/maven2/$artifact" || return
        printf '%s\n' "$work/$name.jar"
    fi
}
collections=$(jar org/jetbrains/kotlinx kotlinx-collections-immutable-jvm 0.4.0)
junit=$(jar junit junit 4.13.2)
hamcrest=$(jar org/hamcrest hamcrest-core 1.3)
classpath="$lib/kotlin-stdlib.jar:$lib/kotlin-test.jar:$lib/kotlin-test-junit.jar:$collections:$junit:$hamcrest"
"$compiler" -Werror -cp "$classpath" "$work/jvm/runtime/LiterateImmutable.kt" "$work/jvm/typechecker.kt" \
    "$here/helpers.kt" "$here/ReadVectors.kt" -d "$work/checker.jar"
java="${JAVA_HOME:+$JAVA_HOME/bin/}java"
suite=ptsrk.pointfree.typechecker
"$java" -cp "$work/checker.jar:$classpath" org.junit.runner.JUnitCore "$suite.TypecheckerTest" "$suite.CatalogueTest"
"$java" -cp "$work/checker.jar:$classpath" "$suite.ReadVectorsKt" "$work/cases.txt"
"$java" -cp "$work/checker.jar:$classpath" "$suite.ReadVectorsKt" --rocq "$work/rocq.tsv" > "$work/KotlinCatalogue.v"
python3 - "$work/KotlinCatalogue.v" <<'PY'
from hashlib import sha256
from pathlib import Path
import sys
if sha256(Path(sys.argv[1]).read_bytes()).hexdigest() != '8a55d987cfb3d897cb59ad093d7a99d886c2a31e0212ddc10f8888b81c806dfb':
    sys.exit('Rocq output differs from the original 396 catalogue goals')
print('All 792 printed terms match the archived Rocq goals.')
PY
if [[ -n ${PTSRK_ROCQ_THEORIES:-} ]]; then
    theories=$(cd "$PTSRK_ROCQ_THEORIES" && pwd -P)
    (cd "$work" && "${ROCQ:-rocq}" compile -q -Q "$theories" PTSrk \
        -Q "$theories/CombinatoryLogic-rk" PTSrk.Combinatory \
        -Q "$theories/Interpretation_of_R" Interpretation_of_R KotlinCatalogue.v)
    echo 'Rocq checked all 396 subject/type pairs.'
fi
