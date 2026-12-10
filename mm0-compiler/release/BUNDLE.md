# PTS-rk MM0 compiler 0.2.0

This bundle contains the JVM and Wasm compilers, their Literate Kotlin and WAT
sources, the PTS-rk checker and one complete certificate from the upstream MM0
tutorial. The source proof is the dependency-complete MM1 prefix through the
public theorem `id`, with the original MM0 specification and its stripped MMB.
The source revision and every file digest are in `manifest.json`. The tutorial
sources are provided under the accompanying upstream CC0 notice.

## Check the certificate

From the extracted bundle directory, run the following with Node.js.

```sh
node mm0-compiler/release/verify.mjs .
```

The verifier transcribes the public `id` statement and its theory from the
pinned specification, reconstructs the expected classifier and checks the
611-byte subject at that 359-byte classifier. The combined 970-byte file is
`tutorial/certificate.bin`. It uses the original five-constructor annotated
encoding. The target check requires only Node.js. To also verify the supplied
MM0 proof, provide the original `mm0-c` with specification parsing enabled.

```sh
MM0C=/path/to/mm0-c node mm0-compiler/release/verify.mjs . --source
```

## What the type says

The classified term proves `Π(A : W). Pr (imp A A)` after abstracting over
these theory parameters in order.

| Parameter | Meaning |
| --- | --- |
| `W` | Carrier for formulas, of type `𝒰₀` |
| `Pr` | Family of rank-zero proof types indexed by formulas |
| `imp`, `not` | Implication and negation operations on `W` |
| `ax_1`, `ax_2`, `ax_3` | The three tutorial axiom schemes, in declaration order |
| `ax_mp` | Modus ponens, taking proofs of `imp a b` and `a` to a proof of `b` |
| `inhabited` | An element of `W`, furnished by the `binding-calls` interpretation |

The translated theorem is closed as an annotated PTS-rk term because these
parameters are explicit binders. Any specialization must supply the
corresponding PTS-rk arguments. The bundled verifier fixes this translation
for this tutorial statement.

## Compile again

The compiler accepts stripped and indexed MMB v1 in the supported profiles
`projection`, `nonbinding`, `binding`, `binding-calls` and
`binding-concrete`. The first three cover hypothesis
selection, nonbinding theorem composition and conversion under a binder.
`binding-calls` also handles scoped theorem instantiation, public transparent
definitions and proof-level dummies. It binds reachable earlier proofs once
and requires explicit public definition equations. `binding-concrete` also
accepts omitted equations and takes their interpretations from the verified
MMB. The binding callers admit up to 128 sorts, 4,096 term declarations,
4,096 judgments, 55 bound names and expression depth 64. The binary,
specification plus theorem name, intermediate reader output and target pair
are each limited to 1 MiB.

```sh
MM0C=/path/to/mm0-c node mm0-compiler/compile.mjs build tutorial/id.mm0 \
  tutorial/id.mmb id /tmp/id.bin wasm binding-calls
cmp /tmp/id.bin tutorial/certificate.bin
node mm0-compiler/check-certificate.mjs build /tmp/id.bin tutorial/classifier.bin
```

Select `jvm` instead of `wasm` to use the Kotlin compiler. Both routes require
`mm0-c`. The JVM route also needs Java. Verification runs in separate
processes and allows 4,000 ms per invocation and 64 MiB of Wasm linear memory
for the target checker by default. It can check annotated lemma lets as
separate original PTS-rk judgments to avoid expanding reused proofs. Set `MM0_VERIFY_TIMEOUT_MS` and
`PTSRK_CHECK_MEMORY_MIB` to positive integers to adjust those limits.
The CLI returns 2 for a resource refusal, 1 for other failures
and 0 after writing the verified output. All failures preserve an existing
destination. `build/checker.wasm` is the stock checker. The derived
`build/checker-bounded.wat` imports the bounded memory and reports allocation
refusal to the host. Its typing operations are identical to the stock checker.

## Rebuild the archive

The source build uses Python with Pygments, Literate Kotlin, Kotlin/JVM, WABT,
Node.js and the two MM0 tools. Build `mm0-rs` and `mm0-c` from the revision
recorded in `manifest.json`, with the C verifier's specification parser enabled.
Point `LITERATE_KOTLIN_DIR`, `KOTLINC`, `WAT2WASM`, `JAVA_HOME`, `MM0RS` and
`MM0C` at the matching tools when they are outside the defaults or `PATH`.
The manifest records the exact versions used for this archive.

```sh
node mm0-compiler/release/build.mjs /path/to/pinned-mm0-checkout /tmp/ptsrk-rebuild
```

The build checks both backends against the same source, classifier and
certificate, then archives the files in sorted order with fixed metadata.
