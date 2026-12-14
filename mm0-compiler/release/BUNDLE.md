# MM0 to Explicit PTS-rk 0.4.0

This standalone compiler translates a named public MM0 theorem and its MMB v1 proof into an XPR7 certificate. The recipient reconstructs the claim from the public specification and the chosen interpretation, then runs the stock Explicit PTS-rk checker. The bundle includes both stock backends, the emitter and recipient sources, and the original native exporter.

## Check the example

From the extracted directory, run the following with Node.js 20 or later.

```sh
node mm0-compiler/check-certificate.mjs build tutorial/id.xpr \
  --public tutorial/id.mm0 id --interpretation tutorial/id.pin
```

The example proves the MM0 tutorial’s `id`, that every proposition implies itself under the tutorial axioms. The 793-byte certificate has 129 entries and a five-byte final classifier. Its public specification and 35-byte definition interpretation are all the recipient needs besides the certificate and checker. The tutorial uses no opaque public definitions. Setting `MM0_EXPLICIT_BACKEND=jvm` selects the bundled JVM kernel with a compatible Java runtime.

To check the manifest, the explicit example and its native counterpart together, run `node mm0-compiler/release/verify.mjs .`. The manifest identifies the source revision, build tools and SHA-256 of every payload file.

## Compile from MM0

Compilation authenticates the complete public specification and proof using a specification-aware `mm0-c`. Supply the pinned verifier through `MM0C` or build the included C source offline. The C source and tutorial are distributed under their accompanying upstream CC0 notices.

```sh
cc -std=gnu11 -O2 vendor/mm0-c/main.c -o build/mm0-c
export MM0C="$PWD/build/mm0-c"
node mm0-compiler/release/verify.mjs . --source
node mm0-compiler/compile.mjs build tutorial/id.mm0 tutorial/id.mmb id /tmp/id.xpr
cmp /tmp/id.xpr tutorial/id.xpr
```

General XPR7 is the default. The shared emitter replays the source prefix through the named theorem, including private declarations. The producer checks its output using the stock Wasm kernel by default. Append `jvm` after the output path to select the other kernel. Both produce the same bytes. The general target accepts stripped and indexed MMB v1.

For a specification with opaque public definitions, append `--interpretation PIN` to both commands. The pin fixes the meaning of the hidden definitions and their transitive dependencies. To prepare it from a trusted source proof, run the following command and distribute the chosen pin with the public specification.

```sh
node mm0-compiler/explicit/definition-interpretation.mjs PUBLIC.mm0 PROOF.mmb THEOREM > public.pin
```

## Native output

The native exporter remains available through its profiles. The following commands reproduce and check its 490-byte annotated proof of the same tutorial theorem.

```sh
node mm0-compiler/compile.mjs build tutorial/id.mm0 tutorial/id.mmb id /tmp/id.bin \
  wasm binding-calls native
cmp /tmp/id.bin tutorial/certificate.bin
node mm0-compiler/check-certificate.mjs build /tmp/id.bin tutorial/classifier.bin
```

The 308-byte subject proves `Π(A : W). Pr (imp A A)` after abstraction over the formula carrier, proof family, implication, negation, four axiom realizers and an inhabitant of the carrier. Its independent classifier takes 182 bytes. The other native profiles are `projection`, `nonbinding`, `binding` and `binding-concrete`.

## Limits and rebuilding

The general compiler defaults to 64 MiB apiece for input and output, a 4,000 ms verification deadline and a 64 MiB Wasm memory or JVM heap budget. Configure these with `MM0_MAX_INPUT_BYTES`, `MM0_MAX_OUTPUT_BYTES`, `MM0_VERIFY_TIMEOUT_MS` and `PTSRK_CHECK_MEMORY_MIB`. The native profiles retain their 1 MiB certificate limit. The command returns 0 on success, 1 on rejection and 2 on resource refusal. It installs the output only after verification succeeds.

The source build uses the MM0 checkout at `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`, its `mm0-rs`, the specification-aware C verifier, Node.js, Python with Pygments, Literate Kotlin, Kotlin/JVM, WABT and a JDK supporting `jar --date`. Set `MM0RS`, `MM0C`, `LITERATE_KOTLIN_DIR`, `KOTLINC`, `WAT2WASM` and `JAVA_HOME` to select tools outside the defaults or PATH. From a source checkout or an extracted bundle, use a fresh output directory.

```sh
node mm0-compiler/release/build.mjs "$MM0_SOURCE" /tmp/mm0-release
```

The builder assembles both stock Wasm modules and compares them with their checked-in binaries, fixes the kernel manifest timestamp and packages both JARs in a stable member order. It checks both exports before writing the sorted archive.
