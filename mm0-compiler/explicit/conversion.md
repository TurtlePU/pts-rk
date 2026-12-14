# Definitions and conversion in Explicit PTS-rk certificates

The `conversion` profile exports a named MM0 theorem whose proof uses transparent definitions, private lemmas and saved conversions. The compiler authenticates the public specification and MMB proof with `mm0-c`. A recipient needs the public specification, theorem name, certificate and the independently chosen interpretation of any opaque public definitions. It reconstructs the conversion obligations and runs the stock XPR7 checker. [Compiler and recipient](conversion.mjs) · [Proof replay](conversion-replay.mjs)

## Unfolding under a binder

Consider `hide {x} (T:wff) = all x T`. MM0 permits the actual argument `atom x`. Unfolding `hide x (atom x)` gives `all x (atom x)`, in which the caller's occurrence of `x` becomes bound. In contrast, the dummy in `blind {.d} (T:wff) = all d T` is private to the definition. An unfolding may choose `y` for `d` only if `y` is fresh for the actual argument. The recipient checks the body against the proposed expression one shared node at a time. It checks formal arguments by identity and checks the chosen dummies against every actual and one another. Rocq proves that any two choices meeting those checks give the same PTS term in every environment. [Scope and unfolding proof](../rocq/theories/mm0_compiler/explicit/Conversion.v) · [Executable examples](../tests/conversion.mjs)

For a conversion from `a` to `b`, reflexivity requires identical nodes. Symmetry reverses the endpoints. Congruence checks their common constructor and opens one obligation per operand. Unfolding checks the stored body and continues from the offered expansion. A cut leaves its saved equality behind the obligation to prove it. Once the obligation has been discharged, later references can cite that exact ordered pair. This ordering prevents an equality from serving as its own proof. [Conversion machine](../rocq/theories/mm0_compiler/explicit/ConversionMachine.v)

Ordinary theorem calls still check their operands and results against the exact instantiated expressions. For an explicit conversion, the checked equalities identify the endpoint labels. The first transport at a label is an annotated identity, and subsequent uses cite the earlier entry. In the original interpretation it has type `Pr(a) → Pr(b)`. Congruence, unfolding and the PTS conversion rule justify that type. No marked β-path has to be written out under each enclosing binder. The optional model exporter opens the macros and constructs an ordinary PTS theorem with the original axiom realizers and premise order. Its output can grow when a definition duplicates an operand. [Stock typing and replay theorem](../rocq/theories/mm0_compiler/explicit/ConversionReplay.v) · [Literal model exporter](conversion-model.mjs)

## Public definition bodies

A public equation fixes the body up to its private dummy names. A declaration such as `def published:wff;` leaves the choice of body to the interpretation. For the latter, the reference file records the opaque definitions in the selected public prefix, their dependencies through private definitions, and the public identities of the primitive operations they use. Arguments, child indices and body nodes have a canonical binary encoding. The recipient compares the whole reference. In the tests, two authenticated implementations of the same public specification define `published` through a private `secret`. The two 52-byte references select different primitive constants. Each accepts its own certificate and rejects the other interpretation. [Reference generator](definition-interpretation.mjs) · [Public check](conversion.mjs)

From the repository root, an example using only visible equations and private definitions is

```sh
f=mm0-compiler/tests/fixtures/local-definitions
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
mm0-rs compile --strip -W "$f.mm1" "$build/local.mmb"
node mm0-compiler/compile.mjs "$build" "$f.mm0" "$build/local.mmb" scoped \
  "$build/local.xpr" wasm conversion explicit
node mm0-compiler/check-certificate.mjs "$build" "$build/local.xpr" \
  --public "$f.mm0" scoped conversion
```

For an opaque public definition, the person choosing the interpretation can produce its reference from a separately trusted implementation. Pass that reference as the final argument to both commands.

```sh
node mm0-compiler/explicit/definition-interpretation.mjs \
  public.mm0 trusted-implementation.mmb theorem > model.defs
```

## Size and independent checks

Let `P` count theorem proof instructions in the selected prefix. Let `D` be the sum over declarations of one record, its parameter descriptors and its prefix unifier instructions, including hypothesis delimiters. A proof instruction carries one numeric field. Each theorem premise consumes a previously pushed proof, and a saved proof contributes a fresh push at each use. This charges all premise, result and transport entries, including their literal classifiers, to the proof stream. Reusing an unfolding carries a reference of bounded width. [Wire definitions and bounds](../rocq/theories/mm0_compiler/explicit/ConversionWire.v)

| Serialized quantity | Rocq upper bound in bytes |
|---|---:|
| Proof-dependent part, including transport entries | 198P |
| Whole compact certificate | 92 + 100D + 198P |
| Largest individual classifier | 35 |
| Inline proof annotations | 198P |
| Marked conversion paths | 0 |
| Separate definition reference, if required | 65 + 96D |

The whole-file theorem uses the declaration lengths read through each MMB table entry. For overlapping offsets the release writer switches to a shared physical directory. Its complete physical bound is 112 + 100(T + R) + 198P bytes for a T-byte directory and R declaration packets. [Physical accounting and both pin formats](release-proof.md#physical-sharing-in-the-declaration-tables) The proof-annotation and path bounds depend only on the proof stream. The compiler's current 1 MiB resource budget is independent of these constants. [Release obligations](../ROADMAP.md#linear-explicit-pts-rk-release)

The public theorem in all 27 trials is `g → g`. Its proof uses a definition that doubles its argument a variable number of times, unfolds under a variable number of binders and uses the resulting equality independently at successive calls. Both stock checkers accepted every file. An extracted Rocq writer reproduced every byte from the source proof words and an independently specified declaration and transport schedule.

| Definition doublings | Binder depth | Uses | Stripped MMB | XPR7 | Largest classifier | Inline annotation bytes |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 1 | 332 | 574 | 5 | 14 |
| 5 | 7 | 1 | 457 | 959 | 7 | 21 |
| 5 | 7 | 2 | 477 | 1,155 | 7 | 42 |
| 5 | 7 | 8 | 598 | 2,332 | 7 | 168 |

The controls include a captured definition dummy, a reversed saved equality, a premature save, an incorrect transport citation, a stock-typable certificate with a false reflexivity step, and an ill-typed term with the required classifier. The model tests also observe which premise and axiom realizers the erased ordinary proof uses. Run `node mm0-compiler/tests/conversion.mjs "$build" "$build/conversion"` for the complete matrix. Set `EXPLICIT_CHECKER_JAR` to the built stock checker JAR to include JVM checking. The fresh audit also compiles the original PTS proofs, runs the kernel and compares its assumption context with pristine upstream. [Tests](../tests/conversion.mjs) · [Fresh audit driver](../tests/check-explicit-rocq.sh) · [Verification record](../../docs/direct-r-handoff/verification/mm0-compiler/conversion-2026-12-14.json)
