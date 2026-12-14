#!/usr/bin/env bash
# Exercise both standalone drivers with a real pipe and no intermediate certificate.
set -euo pipefail
cd "$(dirname "$0")/.."
jar="${1:-_build/kernels/kernels.jar}"
js=(node tools/run.mjs)
jvm=(java -jar "$jar")
input=examples/consistency.bin
expected=examples/consistency.xpr

"${js[@]}" elaborate < "$input" | "${jvm[@]}" check
"${jvm[@]}" elaborate < "$input" | "${js[@]}" check
"${js[@]}" elaborate < "$input" | cmp - "$expected"
"${jvm[@]}" elaborate < "$input" | cmp - "$expected"

# The two literate mains also work as standalone JVM programs.
java -cp "$jar" ptsrk.explicit.Typechecker < "$input" | cmp - "$expected"
java -cp "$jar" ptsrk.explicit.Checker < "$expected"

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for runtime in js jvm; do
    if [[ $runtime == js ]]; then cmd=("${js[@]}"); else cmd=("${jvm[@]}"); fi
    status=0
    "${cmd[@]}" elaborate "$input" "$work/destination" > "$work/out" 2> "$work/err" || status=$?
    [[ $status == 2 && ! -e "$work/destination" && ! -s "$work/out" && -s "$work/err" ]]
    status=0
    "${cmd[@]}" elaborate "$input" < /dev/null > "$work/out" 2> "$work/err" || status=$?
    [[ $status == 2 && ! -s "$work/out" && -s "$work/err" ]]
    # A filename on the command line cannot supply the checker's input.
    status=0
    "${cmd[@]}" check "$expected" < /dev/null > "$work/out" 2> "$work/err" || status=$?
    [[ $status == 1 ]]
    status=0
    printf '\377' | "${cmd[@]}" elaborate > "$work/out" 2> "$work/err" || status=$?
    [[ $status == 1 && -s "$work/err" ]]
    if "${cmd[@]}" check < "$work/out" > /dev/null 2>&1; then exit 1; fi
    status=0
    { cat "$expected"; printf '\000'; } | "${cmd[@]}" check > "$work/out" 2> "$work/err" || status=$?
    [[ $status == 1 ]]
done
# Kotlin readln() signals empty stdin before DataInputStream is opened.
status=0
"${jvm[@]}" check < /dev/null > "$work/out" 2> "$work/err" || status=$?
[[ $status == 1 && ! -s "$work/out" && -s "$work/err" ]]
# The Java probe prints a marker after a successful call to the annotated method.
probe() {
    local status=0
    java -cp "$jar" tests/Applications.java "$1" "$expected" > "$work/out" 2> "$work/err" || status=$?
    [[ $status == "$2" ]]
    if [[ $status == 0 ]]; then
        grep -Fxq 'Checker.checkStdIn returned' "$work/out"
    else
        [[ ! -s "$work/out" ]]
    fi
}
probe valid 0
[[ ! -s "$work/err" ]]
probe bad-title 1
grep -Fq 'java.lang.IllegalArgumentException' "$work/err"
probe broken-pipe 1
grep -Fq 'java.io.IOException: broken pipe' "$work/err"
echo 'Both binary pipelines and rejection cases passed.'
