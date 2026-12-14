#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
build="${1:-_build/kernels}"
mkdir -p "$build"
stage=$(mktemp -d "$build/.jar.XXXXXXXX")
trap 'rm -rf -- "$stage"' EXIT
export PYTHONPATH="${LITERATE_KOTLIN_DIR:-$HOME/air/Literate_Kotlin}${PYTHONPATH:+:$PYTHONPATH}"
for unit in checker elaborator; do
    # The pinned frontend treats ~ arguments verbatim. Give the JVM tangler a quoted
    # byte string when the literate call ends in an escaped line feed.
    python3 tools/listing_scope.py "$unit.lkt" |
        sed -E 's/(▸[?]?writeBytes)~ ([^"\\]*)\\n$/\1("\2\\n")/' > "$stage/$unit.lkt"
    cp "$unit.wat" "$stage/$unit.wat"
    python3 -m literate_kotlin.cli --extract-only --jvm-records -o "$build" "$stage/$unit.lkt"
    # The pinned tangler leaves Term's inherited "volume: expression" in the JVM output.
    # Expand it to a stored property, including the Nat type for literal initializers.
    sed -E -e 's/System\.in([^[:alnum:]_]|$)/System.`in`\1/g' \
        -e '/^sealed interface Term \{$/,/^\}$/ {
            s/^    volume: ([0-9]+)$/    override val volume : Nat = Nat(\1)/
            s/^    volume: /    override val volume = /
        }' \
        -e '/^fun .*: Nat \{$/,/^\}/s/^([[:space:]]*return )([0-9]+)$/\1Nat(\2)/' \
        -e 's/Sort\(0\)/Sort(Nat.ZERO)/g' \
        "$build/$unit.kt" > "$stage/$unit.kt"
    python3 tools/project-jvm.py "$stage/$unit.lkt" "$stage/$unit.kt"
    mv "$stage/$unit.kt" "$build/$unit.kt"
    "${WAT2WASM:-wat2wasm}" "$unit.wat" -o "$build/$unit.wasm"
done
# Keep the ZIP entries at the same DOS epoch in every build time zone.
"${KOTLINC:-kotlinc}" -J-Duser.timezone=UTC -Werror "$build/checker.kt" "$build/elaborator.kt" \
    tools/Main.kt tools/Nat.kt -include-runtime -d "$stage/kernels.jar"
# Kotlin fixes class timestamps. Pin the manifest rewritten to set Main-Class too.
"${JAVA_HOME:+$JAVA_HOME/bin/}jar" --update --date=1980-01-02T00:00:00Z --file "$stage/kernels.jar" --main-class ptsrk.explicit.MainKt
mv "$stage/kernels.jar" "$build/kernels.jar"
