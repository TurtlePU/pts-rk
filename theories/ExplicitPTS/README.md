# Explicit PTS-rk in Rocq

The development uses the original scoped syntax, β-reduction, rank rules and typing judgment. The [main paper](../../explicit/Explicit_PTSrk.pdf) covers compact theorem files and derives the CREW PRAM bound by implementing its radix passes with prefix sums. The [extended version](../../explicit/Explicit-PTS-rk-extended.pdf) also treats standalone tree certificates and the intermediate parallel algorithms. The Rocq badges in both PDFs link to the same [offline source listing](../../explicit/rocq.html).

For a fixed word-width multiplier, a finite interaction net reads any serial stream of $n$ bits and returns one Boolean on its sole output wire. It accepts exactly the encodings of checked theorem files, with $O(n+1)$ parallel rounds and $O((n+1)\log(n+2))$ interactions, including rejection of malformed inputs. The separate tree checker uses $O(n+1)$ rounds and interactions. [End-to-end theorem](research/RadixPhysicalVerification.v) · [Radix construction and work bounds](verification/radix-work.md)

| Manuscript label | Kernel-checked result | Status |
|---|---|---|
| `paths` | Each nonempty path records its start and an offset and target for every contraction. A valid pair exists exactly for β-convertible terms. [Paths](Paths.v) | Complete |
| `rules` | All six explicit constructors, their erasures, explicit contexts, weakened lookup and literal checking. [Judgment](Judgment.v) | Complete |
| `erasure` | Both directions for well-formed ordinary contexts and syntactic uniqueness for a fixed explicit term. [Judgment](Judgment.v) | Complete |
| `budget` | All literal demands in the context and proof, including both cast starts and the claimed result, total at most twice the tree size. [Demands](Demands.v) | Complete |
| `linear` | The delayed type checker agrees with the judgment. The prefix validator recognizes exactly the ordered field trees with correct ends. The erasure index recovers every explicit subtree. Marked steps use a streaming substitution comparison bounded by the supplied target length plus one. [Views](Views.v) · [Framing](Framing.v) · [ErasureIndex](ErasureIndex.v) · [MarkedCheck](MarkedCheck.v) · [Streaming](Streaming.v). The raw decision, linear time and linear space are proved for every record array. [RAMLinear](RAMLinear.v) | Complete |
| `file` | A scoped ordered certificate with rigid earlier names, compact applications under binders, checked entries, elimination into original closed typing and the one-entry converse. [TheoremFile](TheoremFile.v) | Complete |
| `mn` | Raw framing, scope, decision, time bounded by input length plus the cited statement lengths, and linear space. A local scope stack and an absolute global table share earlier statements. The proof counts fixed-size word and pointer operations. [WordBounds](WordBounds.v) · [CompactMachine](CompactMachine.v) · [CompactRefinement](CompactRefinement.v) | Complete |
| `pram` | The deterministic CREW checker starts at the raw word bank, builds all auxiliary tables and accepts precisely the represented tree judgments or checked compact files. For $r$ input records, lane-instruction span is $O(\log^3(r+2))$. Work is $O((r+1)\log^4(r+2))$ for trees, with an additional factor of $1+\lfloor\sqrt{r}\rfloor$ for compact files. [PRAMTheorem](PRAMTheorem.v) | Complete |
| `first` | The first hole gives the exact prefix offset of the unique closed argument. The raw-tree substitution agrees with original PTS substitution, including under binders. [ClosedTarget](ClosedTarget.v) · [Projection](Projection.v) | Complete |
| `pair` | With the preprocessed interval and closedness tables, the three-way decision is exact, with linear total vertex visits and logarithmic levels. A size check and four block-name reads test an actual argument. [PairTest](PairTest.v) · [PairSchedule](PairSchedule.v) · [GlobalNames](GlobalNames.v) | Complete in the preprocessed-table model |
| `inet` | A fixed finite Lafont signature checks both formats and returns the verdict on the designated wire. The bounds cover balanced words, serial words, and arbitrary serial bits, including malformed lengths. Every sound head-only reader takes linear rounds on every accepted stream. [PRAMPortInteraction](PRAMPortInteraction.v) · [PRAMInteraction](PRAMInteraction.v) | Complete |
| `serial-verification` | Physical execution on every raw stream, finite rules and a single Boolean output wire. [End-to-end theorem](research/RadixPhysicalVerification.v) | Complete |
| `marked-argument` | Comparison of a substitution with a closed target by contracting all literal occurrences of the argument. [Closed-argument views](research/AdaptiveMarker.v) | Complete |
| `radix-lower` | An infinite family of accepted files costs $\Omega(n\log n)$ interactions in the naming sorts of the fixed compact schedule. [Sharpness](research/RadixSharp.v) | Complete |
| `serial-lower` | A correct head-only checker takes at least $n$ rounds to accept an $n$-bit stream. [Head-only lower bound](PRAMInteraction.v) | Complete |

A variable at a global position represents a rigid name in the outer part of a telescope. Local binders extend the inner part. The file expansion uses the embedding of the earlier names under every intervening binder. It applies the original substitution lemma when instantiating the globals with their previously checked proofs.

The [verification receipt](verification/receipt.json) records the final kernel check, assumption comparison, source coverage and PDF links. To compare this checkout with the audited sources, run `shasum -a 256 -c verification/sources.sha256` from this directory using the [source manifest](verification/sources.sha256). The [kernel context](verification/context.txt) lists the assumptions inherited from the base.

## Reproduce the checks

Use Rocq core 9.2.0, rocq-stdlib 9.1.0, Equations 1.3.2+9.2 and Dune 3.23.1 in an opam switch. From a Git checkout with the base commit in its history, run

```sh
opam exec -- dune build -j 1 @theories/ExplicitPTS/audit theories/ExplicitPTS/research/RadixPhysicalVerification.vo
DIRECT_R_JOBS=1 make -C explicit rocq
make -j1 -C explicit pdf-extended verify
```

The first command gives incremental compiler feedback. The second runs a fresh build and recursive kernel check with Rocq 9.2, rebuilds pristine upstream at `92e3e26ea5e4382ed596ae8bf8ca9538fe0f7f16`, compares the aggregate assumption reports, and checks coverage of the sources and named declarations. It prints the directory containing the commands, timestamps, logs, exit codes and source hashes. The third rebuilds both editions, checks the examples and validates the artwork and destination of each Rocq badge in both PDFs.

The [Rocq codec](RecordCodec.v) counts four words per prefix record, with one unsigned numeric payload and end offsets measured in records. The PRAM assumes logarithmic input word width and counts lane operations. The interaction net represents bits explicitly and charges each active-pair contraction. Its balanced-word interface specifies the tree shape, occupied prefix, blank padding, and word-width bound. The raw serial-bit interface accepts every bitstring as input. The Kotlin and Wasm programs use the [XPR7 byte format](../../explicit/FORMAT.md). The proofs cover the Rocq record model. The executable implementations and their XPR7 readers are tested separately.
