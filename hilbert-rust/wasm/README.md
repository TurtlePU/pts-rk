# Hilbert PTS-rk in WebAssembly text format

Alexander Kuklev, Pavel Sokolov and GPT6

The hand-written module checks closed Hilbert terms and returns their full annotated β-normal forms and inferred types. The paper traces a nine-byte identity application through decoding, typechecking and readback. It explains the entire module, including the 66 axiom schemes, and includes an executable test file. Both sources are recoverable from the manuscript fences or the PDF attachments. [Paper (PDF)](Hilbert-PTS-rk-WAT.pdf) · [LaTeX/Markdown manuscript](Hilbert-PTS-rk-WAT.tex) · [Rust edition](../README.md)

| Representation | Physical WAT lines | Defined functions | Binary bytes |
| --- | ---: | ---: | ---: |
| Rust checker with byte interface, default WABT disassembly | 9,403 | 78 | 27,078 |
| Hand-written WAT with inline catalogue | 267 | 22 | 2,362 |
| [Hand-written binary, default WABT disassembly](hilbert-flat.wat) | 885 | 22 | 2,362 |

The two default disassemblies differ by 8,518 lines (90.6%). Lines include comments, blank lines and data segments. The comparison uses the same three callable functions and the same serialized outputs. The largest Rust data line is 14,934 characters. [Rust disassembly](rust-baseline.wat) · [Compiled Rust module](rust-baseline.wasm) · [Hand-written WAT](hilbert.wat) · [Assembled module](hilbert.wasm)

Reassembling the Rust disassembly with WABT gives 25,169 bytes and reproduces its 9,403 lines verbatim. Relative to that binary, the hand-written module saves 22,807 bytes.

## Run

From this directory, run `node verify.mjs` to exercise both distributed binaries. It checks 5,323 invocations, including 536 ranked leaves, all 4,489 ordered applications of two zero-rank leaves, dependent substitution, η separation, malformed inputs, and a 70,000-digit rank. The module has no imports. [Complete tests](verify.mjs)

1. Call `prepare(n)` and write all `n` input bytes at the returned unsigned offset in the exported `memory`.
2. Call `run()`. Zero means rejection, with `size()` equal to zero. A successful call returns a nonzero offset.
3. From a fresh view of `memory.buffer`, copy `size()` bytes at that offset. They encode two prefix trees, the normal subject followed by its inferred type. Copy the result before calling `prepare` or `run` again.

The byte sequence `0d 00 01 00 00 01 07 00 00` returns `00 07 00 00 00`, encoding `U₇ : U₀`. Output tag 0 carries a zero-terminated bijective-base-255 rank. Tag 1 carries a four-byte little-endian variable index. Tags 2, 3 and 4 carry two trees and denote neutral application, annotated λ and Π. Input tags follow the Rust edition's postfix grammar. [Input format](../hilbert.rs)

To check a proposed type, run both the subject and the type candidate. The candidate's inferred type must be a sort, and its normal value must match the subject's inferred type byte for byte.

## Rebuild and measure

The reported build used Rust 1.67.1, its `wasm32-unknown-unknown` standard library, the npm WABT distribution `wabt@1.0.37` (tool banner `1.0.36 (git~1.0.37)`), Node 20.2.0 and Python 3. Install the matching Rust target with `rustup target add wasm32-unknown-unknown` for the active toolchain. Put `wat2wasm`, `wasm2wat` and `wasm-validate` on `PATH`. [Rust target documentation](https://doc.rust-lang.org/rustc/platform-support/wasm32-unknown-unknown.html) · [WABT](https://github.com/WebAssembly/wabt)

~~~sh
bash build.sh
~~~

The driver prints its fresh output directory. An optional first argument chooses an output directory. It compiles the original library and its byte adapter with size optimization, fat LTO, one code-generation unit, aborting panics and stripped symbols. It assembles the extracted hand source, disassembles both binaries, reassembles the Rust disassembly, validates all three modules and runs the tests on each. `measure.py` counts physical text lines with `splitlines()`, function declarations and binary bytes. Compiler and printer versions can affect the counts. [Build script](build.sh) · [Rust byte interface](abi.rs) · [Measurement](measure.py)

To build and test the hand module alone, only WABT and Node are needed.

~~~sh
wat2wasm hilbert.wat -o hilbert.wasm
node verify.mjs hilbert.wasm
~~~

## Recover the listings and typeset the paper

~~~sh
python3 ../tangle.py --paper Hilbert-PTS-rk-WAT.tex --out extracted
bash ../build-paper.sh wat
mkdir -p from-pdf
texlua ../pdf-sources.lua Hilbert-PTS-rk-WAT.pdf from-pdf wat
~~~

The paper build uses the same LuaLaTeX/Markdown prerequisites as the Rust edition. It checks both extracted PDF attachments against the corresponding manuscript listings before installing the PDF. [Typesetting prerequisites](../README.md#rebuild-the-pdf)

## Compare the WAT output with Rocq

The Rust edition's `bash ../check.sh` emits `HilbertExamples.v` and prints its build directory. The following command takes the label list from that file, runs the hand-written module, and writes 396 pairs of equations equating the reference declarations with its actual normal subjects and types. Compile `WasmExamples.v` with the same Rocq 9.2 load paths as the Rust edition. The published binary produced the same 396 ground judgements, and Rocq checked all 792 equations. [Emitter](catalogue.mjs) · [Rocq load paths](../check.sh)

~~~sh
node catalogue.mjs hilbert.wasm /path/to/HilbertExamples.v > WasmExamples.v
~~~
