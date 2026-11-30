# Typechecker for pointfree PTSrk in WebAssembly

Alexander Kuklev, Pavel Sokolov and GPT6

The handwritten module checks a closed certificate and returns two prefix trees, the annotated β-normal subject and its inferred type. Its 267 lines of WAT include the complete 66-scheme axiom table. The paper explains the module and its tests line by line. [Paper (PDF)](Typechecker-for-pointfree-PTSrk-in-WebAssembly.pdf) · [LaTeX–Markdown manuscript](Typechecker-for-pointfree-PTSrk-in-WebAssembly.tex) · [Handwritten WAT](hilbert.wat) · [Tests](verify.mjs) · [All editions](../README.md)

## Build, test and measure

Run these commands in `wasm-port/`. To run the handwritten checker alone, use WABT and Node.

~~~sh
wat2wasm hilbert.wat -o hilbert.wasm
node verify.mjs hilbert.wasm
~~~

To reproduce both modules and their disassemblies, run `bash build.sh out`. The build uses Python 3, Rust with the `wasm32-unknown-unknown` target, and WABT’s `wat2wasm`, `wasm2wat` and `wasm-validate` on `PATH`. The published measurement used Rust 1.67.1, the npm distribution `wabt@1.0.37` and Node 20.2.0. An optional `WASM_SYSROOT` or `WASM_LINKER` selects an external target library or linker. [Build driver](build.sh) · [Rust byte interface](abi.rs) · [Measurement script](measure.py)

| Text in the build directory | Physical lines | Functions | Binary bytes |
| --- | ---: | ---: | ---: |
| `rust-baseline.wat`, Rust disassembly | 9,403 | 78 | 27,050 |
| `hilbert.wat`, handwritten source | 267 | 22 | 2,362 |
| `hilbert-flat.wat`, disassembly of the handwritten module | 885 | 22 | 2,362 |

With identical WABT formatting, the handwritten module saves 8,518 lines (90.6%). Reassembling the Rust disassembly gives 25,141 bytes and reproduces the original disassembly byte for byte. The driver validates all three binaries and compares 5,323 inputs on each. A separate two-page memory test checks both an exact fit and the next larger input. [Memory test](size-boundary.mjs)

## Call the module

1. Call `prepare(n)` and write the `n` input bytes at the returned unsigned offset in the exported `memory`.
2. Call `run()`. A zero offset with `size() == 0` signals rejection. On success the offset and `size()` identify the output bytes.
3. Obtain a fresh view of `memory.buffer` and copy the output before calling `prepare` or `run` again.

For example, `0d 00 01 00 00 01 07 00 00` returns `00 07 00 00 00`, encoding `U₇ : U₀`. To check a proposed judgement, run both closed programs. The candidate type must itself have a sort as its type, and its normal tree must equal the subject’s inferred type. [Input format](../README.md#read-a-certificate)

## Extract and verify

~~~sh
python3 ../Rust-port/tangle.py --paper Typechecker-for-pointfree-PTSrk-in-WebAssembly.tex --out extracted
bash ../Rust-port/build-paper.sh wat
texlua ../extract-pdf.lua Typechecker-for-pointfree-PTSrk-in-WebAssembly.pdf extracted wat
~~~

To compare the handwritten module directly with Rocq, run the Rust tests to generate `HilbertExamples.v`. From this directory, run `node catalogue.mjs out/hilbert.wasm /path/to/HilbertExamples.v > WasmExamples.v`. Compile the resulting 396 goals with the same reference load paths as the Rust tests. [WAT equation generator](catalogue.mjs) · [Rust tests](../Rust-port/README.md#extract-and-run)
