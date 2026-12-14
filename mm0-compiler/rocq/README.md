# Rocq proofs for the MM0 compiler

This standalone Dune project preserves the logical module names of the compiler proofs and includes the kernel, combinatory, normalization and arithmetic modules they import. From this directory, in a Rocq 9.2 environment with Equations and Dune installed, run `dune build --root . @all`.

The constructive exporter starts in [Total.v](theories/mm0_compiler/forward/Total.v). [RoundTrip.v](theories/mm0_compiler/binary/native/RoundTrip.v) states the byte-level result and its representability conditions. For the extracted command-line reader and its source and target checks, see the [compiler instructions](../README.md).

For direct Explicit PTS-rk output, [Release.v](theories/mm0_compiler/explicit/Release.v) proves named-theorem correctness and [FileWork.v](theories/mm0_compiler/explicit/FileWork.v) bounds translation and checking. The standalone tree includes the 26 stock-checker proof dependencies reached by the fresh recursive audit. They use this project's existing PTSrk kernel module names. The [runtime sources and Wasm kernels](../../explicit/checker.lkt) come from [the XPR7 checker revision](https://github.com/akuklev/pts-rk/tree/0155e6223a29a81ceb26e504590662ac52e21db5/explicit).

Run the [fresh audit](../tests/check-explicit-rocq.sh) from the repository root with the fixture directory printed by `node mm0-compiler/tests/explicit.mjs "$build" --series`. It builds a separate pristine kernel, checks the transitive assumptions, extracts the reference programs and compares their output with complete certificates. Use a full Git checkout so the audit can read the pristine revision.
