# Rocq proofs for the MM0 compiler

This standalone Dune project preserves the logical module names of the compiler proofs and includes the kernel, combinatory, normalization and arithmetic modules they import. From this directory, in a Rocq 9.2 environment with Equations and Dune installed, run `dune build --root . @all`.

The constructive exporter starts in [Total.v](theories/mm0_compiler/forward/Total.v). [RoundTrip.v](theories/mm0_compiler/binary/native/RoundTrip.v) states the byte-level result and its representability conditions. For the extracted command-line reader and its source and target checks, see the [compiler instructions](../README.md).
