# PTS-rk

Rocq formalization of a rank-based pure type system, direct interpretations of
Tarski–Mostowski–Robinson arithmetic R, set semantics, and normalization bounds.

The original calculus has annotated, scoped terms, sort axioms
`U_i : U_0`, and product rank `max (a + 1) b`. The interpretations use its
original typing judgment, without adding term constructors or changing rules.

## Papers, checkers and compiler

| Development | Paper | Source and verification |
| --- | --- | --- |
| The ranked calculus | [PTS-rk](latex/PTS-rk.pdf) | [Manuscript](latex/PTS-rk.tex) · [Rocq kernel](theories/README.md) |
| Cumulative product ranks | [Cumulative product ranks and the limits of Church iteration](cumulative/PTS-crk.pdf) | [Manuscript](cumulative/PTS-crk.tex) · [Proofs and verification](cumulative/VERIFICATION.md) |
| Pointfree typechecking | [Paper](pointfree-typechecker/typechecker.pdf) | [Literate Kotlin, Wasm and tests](pointfree-typechecker/README.md) |
| Typechecking by normalizing substitution | [Paper](normsubst-typechecker/typechecker.pdf) | [Literate Kotlin, Wasm and tests](normsubst-typechecker/README.md) |
| Explicit certificates | [Explicit PTS-rk](explicit/Explicit_PTSrk.pdf) | [Checker, elaborator and verification](explicit/README.md) |
| MM0 to Explicit PTS-rk | [Compiler](mm0-compiler/compiler.pdf) | [Release, correctness and size bounds](mm0-compiler/README.md) |
| Internal consistency | [Constructive finite-diagram proof](internal-consistency/PTSrk_internal-consistency.pdf) | [Rocq proof and certificate](internal-consistency/README.md) |

Unpublished proof variants, experiments and earlier editions are indexed in the [research archive](https://github.com/akuklev/pts-rk/blob/4bbcefe65aea578603f2802dbc253d32f8c52cea/ARCHIVE.md).

## Rocq developments

The [library index](theories/README.md) gives the import names and audit
targets. The MM0 compiler also carries its pinned Rocq project.

[Expositions of the finished developments](docs/developments/README.md)
provide LaTeX–Markdown sources and compiled PDFs explaining their
infrastructure, theorem statements, key proof arguments and limitations.

| Directory | Rocq library | Main results and boundary |
| --- | --- | --- |
| [theories](theories/README.md) | `PTSrk` | Syntax, typing, confluence, preservation, strong normalization |
| [cumulative](cumulative/README.md) | `PTSrk.Cumulative` | [Products and sort axioms](cumulative/FULL.md), sharp rank-two separation, strong normalization, cost bounds and Church functions |
| [Interpretation_of_R](theories/Interpretation_of_R/README.md) | `Interpretation_of_R` | Shared annotated builders, checker, logic, telescopes, finite certificates |
| [relational](theories/Interpretation_of_R/relational/README.md) | `Interpretation_of_R.relational` | Theorem 4: all axioms, deduction preservation, ground correctness, nonfaithfulness |
| [functional](theories/Interpretation_of_R/functional/README.md) | `Interpretation_of_R.functional` | Theorem 7 and effective original-PTS witnesses, including `Kernel.Theorem5Target` |
| [ZFC_model](theories/ZFC_model/README.md) | `PTSrkModel` | Original typing soundness with explicit set-theoretic parameters; material BZC reduction remains open |
| [NormalizationComplexity](theories/NormalizationComplexity/README.md) | `PTSrk.NormalizationComplexity` | Costed TOWER upper bound, fixed-rank ELEMENTARY bound, linear rank-bound traversal, STLC reduction preserving and reflecting conversion |
| [CombinatoryLogic-rk](theories/CombinatoryLogic-rk/README.md) | `PTSrk.Combinatory` | Closed original/Hilbert correspondence: Agda literal66/compact61, MM0 literal55/52, and a separately checked Rocq standard-N interpretation; internal consistency remains open |
| [self_interpreter](theories/self_interpreter/README.md) | `PTSrk.SelfInterpreter` | Shared algebra folds, tag-free dependent unquotation, faithful compatibility codes and numeral-free combinatory CPS; rank-only dependent algebra remains open |
| [self_consistency](theories/self_consistency/README.md) | `PTSrk.SelfConsistency` | External positive-certificate coverage, all-stage resource bounds and joint native conditional safety; internal admission and consistency remain open |

The separate [constructive internal-consistency proof](theories/internal_consistency/README.md) supplies the witness used in the paper above.

### Original self-consistency program

The [internal consistency takeover](docs/direct-r-handoff/STEP2-TAKEOVER.md)
identifies the first open proof obligation, the two remaining EA deductions,
and the commands for verifying this checkpoint from a full Git clone.

The earlier quantitative resource stage for internal consistency is complete. The
[36-module acceptance](docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/acceptance/final.json)
checks 573 public declarations (1,050 total closed reports), 160 sources/161
objects, complete recursive VM checking and exact fresh-pristine assumptions.
All 2,384 prior proofs were preserved; 36 additions gave 2,420 proof
files at that gate. This is dependency-closure verification, not full repository CI.
[Commands](docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/COMMANDS.md)
and the separate [note audit](docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/note-final/audit.json)
retain the verification evidence.

From original closed source acceptance alone, the actual compressed producer's
recorded resources and encoded history are bounded by
`tower(256*(N+1)^3+18, 2)`, where N is the original serialized source-certificate
size. An external memory calculus, typed degree descent and confluence supply
an independent bound on all original reduction chains and accepted positive
certificates. No output-cap premise or existing final normalization theorem
supplies this result.

Concrete native auxiliary requests construct actual witnesses from measured
inputs and independent checking traces. With fixed method heads, auxiliary
constants and per-frame request counts, their assembly adds a fixed height
offset. The numerical supplied-tower comparison bounds small inputs separately.
These syntax-resource bounds do not prove bit runtime, native all-stage method
typing/admission, or the exact arithmetic proof-code/domain comparison.
[Construction and scope](docs/direct-r-handoff/verification/combinatory-goal5-positive-joint-resources-2026-11-08/CONSTRUCTION.md).

The accepted [stage-zero substitution interface](docs/direct-r-handoff/verification/combinatory-goal5-positive-substitution-2026-11-08/CONSTRUCTION.md)
has now been extended by [joint application/substitution consumers](docs/direct-r-handoff/verification/combinatory-goal5-joint-native-safety-2026-11-12/CONSTRUCTION.md).
The latter prove both checking endpoints and conditional preservation;
successful-history admission remains open. The following paragraph records the
earlier stage-zero result and its standard realization.

Complete raw histories retain stage-zero success and failure at every binder
cutoff. Successful substitution derives true source checking. Native joint
histories reconstruct both checking endpoints and original annotated
substitution, while a shared-algebra U4 package derives Boolean guards and
`Holds(c) -> Holds(e)` for replacement answer `c` and output answer `e`.
Output checking and this conditional truth map are conclusions. Standard
external realization covers actual successful executions with an independent
replacement checking trace; accepted replacement data yields true output.
This is not internal history admission. The returned certificate-code size is
bounded by input size times replacement size. This product estimate is
certificate-only; the quantitative construction separately bounds recorded
resources and concrete native witnesses.

[External source coverage](docs/direct-r-handoff/verification/combinatory-goal5-stratification-2026-11-07/acceptance/final.json)
remains freshly accepted: 107 public reports closed across 36 sources/37 objects,
with complete recursive and fresh-pristine checks. The actual workers produce
accepted positive certificates from every admitted original six-rule proof,
then give original weak-head completion and external raw Bottom rejection.
No normalization witness is added to original admission and no existing final
normalization theorem supplies the result. [Commands](docs/direct-r-handoff/verification/combinatory-goal5-stratification-2026-11-07/COMMANDS.md)
record that dependency-closure audit, not full repository CI.

The earlier [coarse-envelope growth test](docs/direct-r-handoff/verification/combinatory-goal5-positive-source-resources-2026-11-08/GROWTH.md)
diagnoses that majorant, not actual execution complexity. The accepted
quantitative construction now supplies the sharper whole-source bound.
The [current internal-consistency plan](theories/self_consistency/README.md#current-plan)
prioritizes an explicit EA bounded-soundness deduction, first-order H transfer
and the specified interpretation. It retains the native route and its checked
components as an alternative. Native admission, literal `K(C)` and the final
`J(NAT(C))`/Hilbert-MM0 result remain open.

Stage 1 of the consistency roadmap is complete. The
[literal arithmetic trace](theories/self_consistency/ArithmeticCheckerArithmetization.v)
has standard equivalence with the original binary checker, a closed
predicate-only consistency sentence, and an actual EA trace-correctness
deduction. The [full translation](theories/self_consistency/ExplicitTranslationExecution.v)
has proved size, original-support rank and execution bounds;
[resource composition](theories/self_consistency/ExplicitTranslationResources.v)
gives `tower(19*(L+1)^3+151,2)` in original binary length L.
[Fresh verification](docs/direct-r-handoff/verification/combinatory-goal5-stage1-2026-11-13/CHECKS.md)
covers both constructions. Bounded EA soundness is the next stage; the
first-order H transfer and literal interpreted PTS term remain open.

The [continuation construction](docs/direct-r-handoff/verification/combinatory-goal5-continuation-resource-2026-11-12/CONSTRUCTION.md)
now retains generation and low-rank validity through the existing tower
iterator. Its standard execution count is proved, and the binary-checker
constructor instantiates the preservation laws. The independent domain keeps
the same ambient tower under restriction. The full native source checker and
internal admission remain open. [Verification](docs/direct-r-handoff/verification/combinatory-goal5-continuation-resource-2026-11-12/CHECKS.md)
covers the new modules and their complete dependency closure.

Goal 4 remains complete; goal 5 remains open.

[Certificate descent and head termination](docs/direct-r-handoff/verification/combinatory-goal5-roadmap-2026-11-07/COMMANDS.md)
now prove weak-head completion for resource-accepted terms with fuel equal to
their certificate size. An accepted resource certificate for a Bottom probe
refutes original Bottom typing. Original-proof resource admission and native
internal soundness remain open.

The [source-coverage pilot](docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/SEMANTIC-BLOCKER.md)
stops the attempted low-Good/direct coded-stack interface at dependent
application. The new external construction does not repair that native payload
interface. Independently,
[typed equality certificates](theories/self_consistency/TypedEqualityCertificates.v)
and their [raw codec](theories/self_consistency/TypedEqualitySerialization.v)
pass [fresh acceptance](docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/acceptance/final.json):
75 public reports closed across 20 source versions. They retain typed equality
endpoints and construct a one-way translation of accepted raw inputs to the
existing checker, including closed Bottom inputs.
[Source review](docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/REVIEW.md)
and [commands](docs/direct-r-handoff/verification/combinatory-goal5-coverage-2026-11-07/COMMANDS.md)
record the scope. No internal checker-trace comparison or consistency
inhabitant is claimed.

The native unselected-variable clause passes [fresh acceptance](docs/direct-r-handoff/verification/combinatory-goal5-unselected-2026-11-05/acceptance/final.json).
Its fibres have rank 12; the constructor has full type rank 12, and generation
and payload consumers have full type rank 13. They derive all eight endpoint
generations and extract the literal payloads. Standard realization
proves original `push`/`subst_at` and worker agreement, with source/target scope
proved separately. Proof and stream remain unchanged, with an empty use log.
This supplies no Analysis/Valid transport or general traversal.

Native annotated source substitution now passes [fresh acceptance](docs/direct-r-handoff/verification/combinatory-goal5-source-substitution-2026-11-06/acceptance/final.json).
`Subst k v M M′` has a U4-valued motive and fibres U14; recursive constructors
and consumers have full types in U15. Constructors use independent input
generation and operation guards; consumers derive both endpoint generations
and compute the output by folding actual payloads. Standard witnesses identify
that computation with original `subst_at`, including product and lambda
annotations, and construct native scope at the computed result. Arbitrary-inhabitant scope and Analysis/Valid transport
are not claimed.

The [joint Walk/Arguments construction](docs/direct-r-handoff/verification/combinatory-goal5-native-walk-2026-11-06/COMMANDS.md)
now supplies all seven native constructors, both Analysis endpoints and
`Valid(needs) -> Valid(source) -> Valid(target)`, deriving all three Boolean
guards in the same fold. Its motive is U5, fibres U18 and actual consumer types
U19; Valid remains U1. These consumers apply to joint certificates with explicit
compatibility guards. The original contract has a [formal re-entry blocker](docs/direct-r-handoff/verification/combinatory-goal5-step1-boundary-2026-11-07/BLOCKER.md):
raw source Analysis and low Valid do not suffice to construct target Analysis
at the same classifier. The counterexample uses an open low-Bottom context;
external accepted-input substitution remains proved. A [low-observation revision](docs/direct-r-handoff/verification/combinatory-goal5-reentry-revision-2026-11-07/REVISED-INTERFACE.md)
now lowers the actual Analysis interface and handles low Bottom after opening
a U0 algebra. It also proves an external type-sensitive weak-head separation
criterion. Three additions now pass fresh acceptance: external raw
Analysis/ArgumentAnalysis guarantees literal worker completion, exact ordered
use logs and suffixes even for false residuals; native failure evidence persists
with a separate false status; and the earlier mismatch enters that branch from
its actual source Valid, using genuine selected outputs and closed operational
inputs. [Fresh acceptance](docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/acceptance/final.json)
closes all 95 public reports (409 total) across 112 sources and 113 objects.
Fresh build/full recursive VM pass in 1915.690s/2508.916s; pristine build/kernel
pass in 3.209s/6.383s with exact inventory agreement. All 2326 prior proofs are
preserved; [commands and evidence](docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/COMMANDS.md)
retain every focused attempt and the archive's 229 artifacts/133 canonical
source references.
The [earlier resource protocol](docs/direct-r-handoff/verification/combinatory-goal5-failure-reentry-2026-11-07/FAILURE-PROTOCOL.md)
keeps this status distinct from the target residual. Uniform native execution,
compatible assembly and general re-entry remain unproved. Resource-accepted
probe termination is now proved externally; native original-proof coverage,
internal soundness and the exact consistency/MM0 target remain open.

The separate [Good interface](theories/self_consistency/ResourceConditionalObservations.v)
has rank-3 fibres, a rank-4 `Can2` guard, conditional elimination into a low
payload and a literal-conjunction map. Its payload `P:U0` cannot contain
operational outputs of type `C:U3`. Its separate [fresh acceptance](docs/direct-r-handoff/verification/combinatory-goal5-conditional-observation-2026-11-07/acceptance/final.json)
closes 27 public reports (42 total) across 29 sources/30 objects; fresh build
and full recursive VM pass in 58.450s/27.207s with exact pristine inventory.
Six-rule closure, native worker realization and re-entry remain open.

The checked STLC reduction supports the paper's lower-bound argument using an
external hardness theorem; that theorem and machine-level TOWER-completeness
are not themselves formalized here. The set-model
[foundation audit](theories/ZFC_model/BZC_AUDIT.md) distinguishes supplied-model
soundness from an interpretation inside BZC + GCH + V_(omega+omega).

## Build and audit

Use OCaml 4.14.2, Dune 3.23.1, Rocq 9.2.0, Stdlib 9.1.0, and
Equations 1.3.2+9.2. See [toolchain and CI instructions](docs/DirectR-CI.md)
for the exact opam setup. In that environment, from the repository root:

```sh
dune build
dune build @theories/Interpretation_of_R/relational/audit
dune build @theories/Interpretation_of_R/functional/audit
dune build @theories/ZFC_model/audit
dune build @theories/NormalizationComplexity/audit
dune build @theories/CombinatoryLogic-rk/audit
dune build @theories/self_interpreter/audit
dune build @theories/self_consistency/audit
```

Audits print public theorem types and/or transitive assumptions on compilation.
Use a new absolute `--build-dir` to obtain fresh output rather than cached
success. The full local CI check also validates the workflow and compiles an
isolated pristine upstream snapshot:

```sh
bash tools/check-local-ci.sh
```

This runs the staged build on the host; it does not emulate GitHub's Ubuntu
runner or its setup/upload actions. Logs and resolved toolchain versions are
retained by the driver. See [tools](tools/README.md) for smaller checks.

## Reading and contributing

- [Paper and slides](latex/README.md), the
  [harmonized arithmetic manuscript](PTS_rk_interprets_Tarski_Mostowski_Robinson_arithmetic_R_harmonized.tex),
  and the estimator prototype [rank.agda](rank.agda).
- [Documentation index](docs/README.md), [live state](docs/direct-r-handoff/STATE.md),
  and [decisions](docs/direct-r-handoff/DECISIONS.md).
- [Self-interpretation research note](PTS-rk_self_interpreter.tex) and
  [compiled PDF](PTS-rk_self_interpreter.pdf).
- [AGENTS.md](AGENTS.md) for proof integrity, verification, and continuity rules.
- [Vendored dependencies](vendor/README.md), with their own license/provenance.

Historical handoff attachments and verification logs retain their recorded
paths. Current arithmetic and set-model paths begin with `theories/`;
their Rocq import namespaces have not changed.
