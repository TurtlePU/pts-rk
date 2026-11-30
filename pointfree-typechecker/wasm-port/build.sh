#!/usr/bin/env bash
# Cross-compile the original checker and compare it with the tangled WAT edition.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd -P)
out=${1:-$(mktemp -d "${TMPDIR:-/tmp}/hilbert-wasm.XXXXXX")}
mkdir -p "$out"
out=$(cd "$out" && pwd -P)
printf 'Build directory %s\n' "$out"
rust=$here/../Rust-port
python3 "$rust/tangle.py" --check
paper=$here/Typechecker-for-pointfree-PTSrk-in-WebAssembly.tex
python3 "$rust/tangle.py" --paper "$paper" --check
python3 "$rust/tangle.py" --paper "$paper" --out "$out"

flags=(--edition=2021 --target wasm32-unknown-unknown -C opt-level=z -C panic=abort -C codegen-units=1)
if [[ -n "${WASM_SYSROOT:-}" ]]; then flags+=(--sysroot "$WASM_SYSROOT"); fi
link=(-C lto=fat -C strip=symbols)
if [[ -n "${WASM_LINKER:-}" ]]; then link+=(-C "linker=$WASM_LINKER"); fi
rustc --version
wasm2wat --version
# Rust includes source filenames in panic locations. Keep the measurement independent of the checkout path.
cd "$rust"
rustc "${flags[@]}" -C embed-bitcode=yes --crate-type=rlib hilbert.rs -o "$out/libhilbert.rlib"
cd "$here"
rustc "${flags[@]}" "${link[@]}" --crate-type=cdylib --extern "hilbert=$out/libhilbert.rlib" \
    abi.rs -o "$out/rust-baseline.wasm"
cd "$out"
wasm2wat rust-baseline.wasm -o rust-baseline.wat
wat2wasm hilbert.wat -o hilbert.wasm
wasm2wat hilbert.wasm -o hilbert-flat.wat
wat2wasm rust-baseline.wat -o roundtrip.wasm
wasm2wat roundtrip.wasm -o roundtrip.wat
cmp rust-baseline.wat roundtrip.wat
for f in rust-baseline.wasm hilbert.wasm roundtrip.wasm; do wasm-validate "$f"; done
node verify.mjs hilbert.wasm rust-baseline.wasm roundtrip.wasm
node --wasm-max-mem-pages=2 "$here/size-boundary.mjs" hilbert.wasm
python3 "$here/measure.py" "$out"
