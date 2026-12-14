# Direct MM0 certificates for Explicit PTS-rk

The compiler reads the public MM0 declaration and the original MMB proof and writes a stock XPR7 file. The recipient reconstructs the expected theorem from the public inputs. The stock-checkable chain profile produces 2,539 bytes at 64 atoms with an 8-byte maximum statement. It preserves independent axiom choices in every model. A 64-atom chain also admits a 2,074-byte relative proof with an 11-byte maximum statement. The public check of its axiom and rule citations gives it an arbitrary-model interpretation. Exporting a closed iterator theorem gives 5,352 and 155 bytes respectively. The literal arbitrary-model telescope gives 85,261 and 970 bytes. [Compact public chain theorem](chain-cuts.md) · [Relative proofs and their meaning](tagged-unary.md) · [Closed iterator and specialization](abstract-chains.md) · [Stock checker](../../explicit/checker.lkt) [Named-theorem correctness, physical size and replay cost](release-proof.md) [Byte-level correctness, verifier backends and budgets](runtime-refinement.md)

The `conversion` profile handles public and private definitions, including saved unfoldings under binders. It emits zero marked path bytes. Eight uses of an equality under seven binders took 2,332 bytes with a 7-byte largest classifier. [Public interface, proof and size trials](conversion.md)

The `scoped` profile reuses shared open expressions under nested binders and supports private lemmas and proof-local dummies. At eight doublings the two closures cite one expression in a 1,760-byte certificate. The public recipient checks the MM0 freshness conditions and the stock checker verifies the PTS proof. [Commands, bounds and controls](scoped.md)

The `symbolic` profile accepts general nonbinding rules. A depth-12 shared expression used in two public arguments takes 1,578 certificate bytes with a 7-byte largest classifier. A recipient reconstructs every required call link from its public inputs and the expression table. [Commands, bounds and model interpretation](symbolic.md)

## Run a certificate

Run these commands from the repository root with the compiler toolchain and a specification-checking `mm0-c` on the path. The binary public reader can also run on the JVM by changing `wasm` to `jvm`. Both frontends feed the same direct JavaScript emitter.

```sh
build=$(mktemp -d)
bash mm0-compiler/build.sh "$build"
fixture=mm0-compiler/tests/fixtures/composition
"${MM0RS:-mm0-rs}" compile --strip -W "$fixture.mm1" "$build/composition.mmb"
node mm0-compiler/compile.mjs "$build" "$fixture.mm0" "$build/composition.mmb" \
  shared "$build/shared.xpr" wasm nonbinding explicit
node mm0-compiler/check-certificate.mjs "$build" "$build/shared.xpr" \
  --public "$fixture.mm0" shared nonbinding
node explicit/tools/run.mjs check < "$build/shared.xpr"
```

For a concrete theory, the public inputs include the interpretation. This example alternates the types A = 𝒰₀ and B = A → A. The seed has value 𝒰₇. Successive implications lift a value to a constant function and apply that function to 𝒰₀. Changing the seed to 𝒰₈ gives another valid model with exactly the same entry classifiers. The recipient checks the entire model prefix, including the seed's proof. [Example generator](../fixtures/ground-chain.mjs)

```sh
node mm0-compiler/fixtures/ground-chain.mjs "$build/example" 64
d="$build/example"
"${MM0RS:-mm0-rs}" compile --strip -W "$d/chain.mm1" "$d/chain.mmb"
node mm0-compiler/compile.mjs "$build" "$d/chain.mm0" "$d/chain.mmb" last \
  "$d/last.xpr" wasm ground-unary explicit "$d/model.xpr"
node mm0-compiler/check-certificate.mjs "$build" "$d/last.xpr" \
  --public "$d/chain.mm0" last ground-unary "$d/model.xpr"
```

## Source replay and interpretation

| Profile | Public meaning and compilation |
| --- | --- |
| `projection` | Formula parameters denote rank-zero types. The original curried classifier is preserved literally. A run of identical argument types can be discarded by composing two previously checked half-blocks. The proof still selects the actual MM0 hypothesis, including its position among duplicate hypotheses. |
| `scoped` | Store the mask and sort of each formal once. Check theorem freshness, close open operands over selected atoms and take dummy inhabitants from the public interpretation. [Scoped certificate](scoped.md) |
| `symbolic` | Intern scoped expressions and instantiate earlier public or private rules by index. The stock checker validates each required operand and result link. [Symbolic certificate](symbolic.md) |
| `nonbinding` | Quantify over carriers, proof families, operators and earlier axiom realizers. Intern expression nodes in the MMB unifier and proof heap. Write a shared argument once using a scoped let. Cite each reachable earlier lemma as an XPR7 global and bind a multiply used proof locally. Every actual and premise is checked against the callee's unifier. |
| `ground-calls` | One strict provable sort and nullary atoms with arbitrary ordered premise lists. Intern remaining function types. Preserve saved calls and private lemmas, including open hypotheses. Reconstruct the ground public interface and verify the whole file with stock XPR7. [Ground format and verification](ground-calls.md) |
| `tagged-unary` | Ground facts and one-premise rules, including multiple paths, private lemmas and cycles. Distinguish atoms by rank tags and validate the shape of the relative proof as part of the public pin. Its complete file is linear and statements have bounded size. [Reflection and model interpretation](tagged-unary.md) |
| `abstract-chain` | A closed ground goal has a unique path of unary public axioms back to a seed. Replay private calls to obtain the seed and distance. A binary iterator works for every interpretation and specializes to the original arbitrary-model telescope. [Construction and accounting](abstract-chains.md) |
| `ground-unary` | One provable sort, nullary atom symbols and ground declarations with zero or one premise, including private lemmas. Each source axiom has a public checked realizer. The selected theorem proves its closed interpreted proposition or implication. Each reachable source-call node contributes a single indexed XPR instruction. |

The nonbinding classifier depends only on the public file and selector. It keeps every operator observable in the hypotheses, conclusion or relevant public axiom declarations. Other operators with identical signatures can use a common parameter. A full model restricts to its representative, and a compact model supplies that representative for each omitted operator. Their public formulas agree. Identical axiom declarations can likewise use the same realizer. When the goal is a hypothesis and no earlier public axiom conclusion matches it, every proof of the goal must originate at a local hypothesis. Following the originating premise through earlier lemmas recovers the actual witness. Its type needs only the public fields in the selected judgment. [Public classifier and emitter](compiler.mjs) · [Source graph](nonbinding.mjs) · [Rocq proof of the origin property](../rocq/theories/mm0_compiler/explicit/Origin.v)

In a shared expression, a nonleaf operand used twice by the same parent becomes that parent's local argument. An operand shared by different parents is bound outside their common expression. At a theorem boundary a let may require a β-conversion to the chosen public spelling. The emitter constructs both marked paths and a formation proof for the target type. Closing a one-sided conversion first preserves the common operand. At depth 12 the converted doubling fixture uses 826 path bytes. [XPR7 proof writer](xpr.mjs) · [Wire rules](../../explicit/FORMAT.md)

A `ground-unary` model is itself an XPR7 file. For each MM0 atom, its entry exposes the assigned closed type T through the classifier Π x:T. T. The supported types use universes, products and scoped variables. For each public axiom, in order, the next entry proves its interpreted classifier. The compiler copies the entries into the result, updates the count, then writes the reachable source lemmas in dependency order. A fact uses `Global`, an implication consumes its premise with `Use`, and a one-premise lemma binds one local variable. Comparing every model entry against the independently supplied prefix pins any earlier global used by a realizer. The stock checker validates the whole file before publication. [Ground emitter and prefix check](ground.mjs)

## Size and correctness

Let I be the byte length of the public interpretation, L the largest encoded atom type, R the number of emitted MM0 theorem rows, and q the total number of base facts, selected hypotheses and unary calls on their retained proof paths. In a unary proof each step has at most one premise. It lies on one path in its source row and a reference to a private lemma ends at its global. Thus q is at most the number of original proof instructions across those rows. This count includes proofs that reuse a saved result. [Direct source replay](nonbinding.mjs)

For the realized profile the complete file occupies at most **I + 15 + 17q + (4L + 3)R bytes**. The replacement entry count can grow by at most 15 bytes. Each retained proof step writes one opcode and a Nat of at most 16 bytes. For a unary row the extra fields are the domain formation, the lambda tag and its result type, the entry terminator and the literal implication. Formation uses one postfix field for each corresponding field of the restricted domain. The largest statement is at most **max(mᵢ, 2L + 1)**, where mᵢ includes every statement in the model. A sharper per-row charge for types A and B is 2|A| + 2|B| + 3. [Whole-file byte and statement bounds in Rocq](../rocq/theories/mm0_compiler/explicit/GroundSize.v) · [Instruction counts, typing and entry costs](../rocq/theories/mm0_compiler/explicit/Ground.v)

For a fixed bound on interpreted atom size, a public prefix costing O(D) bytes and O(M) per statement gives O(N) file size and O(M) maximum statement size. The proof-dependent suffix costs O(P) plus declaration-owned formation and statement fields. A varying interpretation must meet those same budgets, including its private proofs. The ground emitter scans declaration tables, walks the retained unary paths and copies the output. Ordinal references use direct indexed tables. Its construction takes O(N + I + output) word operations after public parsing and source authentication. Substitution of the two size bounds into the target record-machine theorem gives O(NM) checking work and O(N) checker space. The end-to-end refinement of the MMB and XPR7 byte implementations to those machines remains open. [Cost model and input accounting](../EXPLICIT-TARGET.md) · [Checker word bounds](../rocq/theories/ExplicitPTS/WordBounds.v)

Rocq proves that a ground trace yields an accepted explicit proof for its source atom, that appending each closed or unary lemma preserves a checked file, and that eliminating the checked prefix yields an inhabitant of the designated closed type in the original PTS-rk typing judgment. For the public doubling family e₀ = x, eⱼ₊₁ = f(eⱼ,eⱼ), it proves erasure to the source tree, checkedness and linear bounds for the whole certificate and its statement for arbitrary depth. An extracted Rocq writer with the shared canonical Nat codec reproduces all bytes of six independently compiled certificates at depths 0, 1, 2, 4, 8 and 12. [Ground correctness](../rocq/theories/mm0_compiler/explicit/Ground.v) · [Doubling construction](../rocq/theories/mm0_compiler/explicit/Sharing.v) · [Wire fields and bounds](../rocq/theories/mm0_compiler/explicit/Wire.v)

## Measurements and remaining boundary

All sizes below are bytes. M counts the largest MMB table entry and its argument and deduplicated unifier data. n includes the XPR header, source-derived lemmas and any public model. m includes private and model statements. The complete series records original proof bytes P, declaration bytes D, each individual output statement, literal annotation and path bytes, and source and target instruction counters. The last column sums the callee parameter and unifier bytes over theorem calls in the input. One-shot local times for the compiler, public pin, public parser and binary declaration scan go into the test directory's `timings.tsv`. Parsing the human-readable MM0 specification has its own input cost. [Measurements](measurements.tsv) · [Fixture generator and independent checks](../tests/explicit.mjs)

| Source proof | MMB | M | n | m |
| --- | ---: | ---: | ---: | ---: |
| Composition with a saved proof used twice | 549 | 48 | 3,605 | 101 |
| Middle of 240 equal hypotheses | 1,039 | 498 | 19,582 | 838 |
| Public doubling, depth 12 | 187 | 56 | 2,039 | 308 |
| Private proof actual, doubling depth 12 | 296 | 33 | 1,675 | 80 |
| Theorem call with a conversion, doubling depth 12 | 248 | 55 | 3,909 | 194 |
| 64 irrelevant axioms surrounding a projection | 2,577 | 20 | 135 | 23 |
| 64 essential ground axioms, abstract theorem | 3,007 | 14 | 85,261 | 970 |
| Same proof with public cut selectors | 3,007 | 14 | 2,539 | 8 |
| Same proof with the tagged public check | 3,007 | 14 | 2,074 | 11 |
| Same proof as an abstract binary iterator | 3,007 | 14 | 5,352 | 155 |
| Same proof under the supplied interpretation | 3,007 | 14 | 2,967 | 11 |

For the middle projection, the two runs of skipped hypotheses are built by halving their lengths. At each depth there are at most two neighbouring block lengths per run and two result ranks. The literal types per depth therefore form a geometric sum. For the repeated-call fixture, holding arity at eight and increasing the calls from two to eight grows the output from 1,877 to 4,781 bytes. Increasing arity also increases the suffixes written for curried applications. These are separate effects. [Full series](measurements.tsv)

For the literal model telescope, the maximum-statement bound fails. Consider a seed c₀ and axioms cᵢ → cᵢ₊₁. Removing a link admits an interpretation where exactly the atoms before the missing link hold. Every link therefore matters for the final entailment. With one public binder per link, k binders require at least 2k + 1 literal statement nodes. Decorating k consecutive lambdas costs at least k² proof words. Each source axiom has constant word size. The binary iterator gives linear checking work on this family, with a logarithmic largest statement. The tagged relative proof gives bounded statements throughout a ground unary theory. It requires the public check of permitted proof instructions. Ground multi-premise calls have bounded-size operand evidence. The conversion profile bounds the wire cost of parameterized calls, binding and definition conversion. The [decoded-machine proof](release-proof.md) bounds the complete file, replay and stock checking. Milestone 7 covers byte-level refinement. [Literal telescope](../rocq/theories/mm0_compiler/explicit/Wire.v) · [Closed iterators](abstract-chains.md#sizes-and-checking-work) · [Relative proofs](tagged-unary.md) · [Remaining obligations](../EXPLICIT-TARGET.md)

To reproduce the series, run `bash explicit/tools/build-kernels.sh`, set `EXPLICIT_CHECKER_JAR="$PWD/explicit/_build/kernels/kernels.jar"`, export it and run `node mm0-compiler/tests/explicit.mjs "$build" --series`. Pass the printed fixture directory to `bash mm0-compiler/tests/check-explicit-rocq.sh` for the fresh kernel audit and byte comparison. The compiler currently caps each input and the complete output at 1 MiB. The public nonbinding reader also limits public expression depth to 64 and arity to 255. [Reader and bounds](../nonbinding-signature.lkt) · [Fresh verification driver](../tests/check-explicit-rocq.sh)

The table contains 114 representative cases. Adding `--all-chains` gives 586 cases, covering all 1–255 atom counts supported by the public reader on authenticated MMB input. At every count the stock JVM and Wasm checkers accept both compact exports. The independent Rocq extraction reproduces the complete tagged file, both the iterator and original public classifiers, and the iterator’s complete file length. Stock elaboration of the kernel-typed ordinary proof reproduces every byte of the direct original-model export at 1, 8, 16, 32 and 64 atoms. Six shared-expression fixtures also match their extracted files byte for byte. The combined audit with the chain-cut profile reports 48 closed declarations and 236 recursively checked libraries against the pristine assumption context. Its extracted writer also reproduces all 255 complete chain-cut files and the three duplicate-axiom fixtures. [Verification driver](../tests/check-explicit-rocq.sh) · [Independent public check](tagged-unary.md) · [Original theorem and iterator specialization](abstract-chains.md)

The measured series used upstream MM0 revision `0d414c0bfdaaeb7fea571895127abc1fa5a3d956`. SHA-256 identifies the stock checker source as `6347e36328189f7efed5f041d88884c6b9b3bc2898e2a00202ff2977b85fd01b` and its Wasm binary as `04c7397fd170dee8b3a51bc08d80e2d8734f91ca10f08f079621bc762000a7c7`.
