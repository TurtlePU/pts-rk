# Positive certificates and the remaining internal construction

The external source-coverage step now passes [fresh acceptance](acceptance/final.json):
107 public reports closed (135 total), 36 sources/37 objects exact, complete
recursive checking and an exact fresh-pristine inventory. An actual
program constructs accepted positive normalization certificates from **every
accepted original six-rule certificate in a well-formed context**. It invokes
no existing final normalization theorem. This removes the supplied-normalization
premise from the source interface; bounded native realization and the exact
internal consistency statement remain open. [Commands and evidence](COMMANDS.md)
retain the focused attempts and all completed audit stages. This is dependency-closure acceptance, not full repository CI.

## The concrete finite Boolean relation

The candidate follows the original positive `SN`, `SNx` and `WHR_SN` rules in
[SN.v](../../../../theories/SN.v). Products retain certificates for both fields;
lambdas retain annotation and body certificates; beta expansion retains
annotation, argument and reduct certificates. Terms remain the original
annotated `Syntax.Term nat n`. No active-position erasure or replacement typing
calculus is introduced.

[PositiveNormalizationCertificates.v](../../../../theories/self_consistency/PositiveNormalizationCertificates.v)
defines finite mutually recursive `NCert`, `ACert` and `WCert` trees and their
Boolean checkers. No tree stores a typing or normalization theorem. An
expansion witness computes its literal target by original substitution and
function-position wrapping. Accepted trees imply the corresponding original
positive normalization judgment. Renaming preserves the same certificate data.

[PositiveNormalizationSerialization.v](../../../../theories/self_consistency/PositiveNormalizationSerialization.v)
uses the existing finite alphabet and scope-checked term decoder:

```text
valid(n, t, d) =
  match decode_term(t, n), decodeN(d) with
  | Some M, Some c => checkN(M, c)
  | otherwise     => false.
```

All certificate constructors roundtrip. This is a Boolean check on supplied
finite evidence, not a decision procedure for normalization of a bare term.
It is the normalization-evidence component of a possible lower-grade
predicate; the original context, classifier and grade remain separate source
information. It is external Rocq code, not a constructed native PTS Boolean
program.

The [evaluation module](../../../../theories/self_consistency/PositiveNormalizationEvaluation.v)
follows the expansion spine. Acceptance proves actual original `RkEval.whnf`
completion with fuel `head_budget c`; an accepted certificate for the existing
Bottom probe refutes original closed Bottom typing. The raw evaluator does not
rerun acceptance, and its correctness theorem requires `valid=true`. This
terminal connection uses the proved probe separation, not an assumed normalizer.

## Actual stratified substitution and application

[PositiveNormalizationStratified.v](../../../../theories/self_consistency/PositiveNormalizationStratified.v)
constructs the complete family of application/substitution workers by one
recursion on a natural budget. Application at stage `S r` uses substitution at
stage `r`; substitution at a stage uses that stage's already constructed
application worker. Each helper recurses structurally on finite certificate
data. The success theorems cover every rank, every binder cutoff, arbitrary
well-formed open contexts and dependent codomains.

The strengthened atomic substitution invariant is essential. The worker
returns either atomic evidence or general normal evidence; in the latter case
it retains formation of the **original classifier** at some grade bounded by
the current stage. For an application, original substitution typing then gives
the transformed product's formation bound, so the available application worker
applies. Product inversion bounds the original result's grade by the same
stage. At stage zero, the non-atomic function branch would place a product in
`U0`, contradicting `max(a+1,b)>0`.

For a lambda at application stage `S r`, product inversion gives domain grade
at most `r`. Original type stability transfers that grade to the literal
lambda annotation; typing conversion retypes the actual argument at that
annotation. The substitution worker then constructs the certificate of the
literal annotated reduct. Context lookup, regularity and conversion stability
also establish the selected-variable classifier bound. Thus `Ui:U0` and typed
conversion are covered, rather than excluded by a syntactic grade convention.
The earlier grade-zero and grade-one pilots are superseded by this uniform
construction; their focused evidence remains provenance.

## From original source certificates

[PositiveNormalizationSourceCoverage.v](../../../../theories/self_consistency/PositiveNormalizationSourceCoverage.v)
defines `produce G p`. Its theorem is:

```text
wf G -> NativeProofCodes.check G p = true ->
  exists d, produce G p = Some d /\ checkN(subject p, d) = true.
```

Sorts and variables produce atomic certificates directly. Products and lambdas
recursively produce certificates for their literal fields, including
annotations. No normalized context-lookup premise is needed. Conversion keeps
the subject and its produced certificate; the original checker independently
justifies the new classifier and sorting evidence. Arbitrary untyped middle
terms in an equality certificate never become normalization obligations.

For application, the program computes

```text
formation_budget(G, P) =
  max(context_literal(G), maxRankLiteral(P)) + nodes(P),
where P is the literal product classifier.
```

Original regularity supplies existence of its formation rank in the proof.
The existing [SortBounds.typed_sort_rank_bound](../../../../theories/NormalizationComplexity/SortBounds.v)
places that rank below the computed budget using confluence, preservation and
syntax bounds, without normalization. The program uses the computed number,
not a witness extracted from a Rocq `Prop`. It needs no extra formation-proof
field in the source application constructor. This is a **rank bound**, not yet
a bound on output certificate size or construction time.

The accepted child certificates required by the stratified workers are now
outputs of this producer's recursive calls. They have not been added to the
admission condition for original proofs. The theorem is external all-source
coverage for the existing finite checker; it does not make the still-open
native source packets or internal source induction automatic.

[PositiveNormalizationSourceInterface.v](../../../../theories/self_consistency/PositiveNormalizationSourceInterface.v)
now composes the actual raw programs. `raw_source_admission` takes only the
existing `raw_check q=true`, decodes the independently checked context and
source certificate, and proves that `produce_raw q` returns an accepted
normalization output. No normalization witness is added to the raw input.
`source_evaluation` derives actual original weak-head completion from the
produced certificate. The grade-one instance constructs a probe certificate
from a hypothetical typed Bottom subject, and the existing terminal separation
gives `raw_bottom_rejected q : raw_bottom_check q=false` for every raw code.
These are external Rocq theorems about the existing finite checker; they do
not constitute an internal refutation term or identify the intended arithmetic
trace predicate. The interface is included in the same fresh acceptance.

## The fixed-program boundary

The existing [PTSNormalObstruction](../../../../theories/CombinatoryLogic-rk/agda/PTSNormalObstruction.agda)
rules out its fixed-program faithful normal-representation interface under the
explicit machine-simulation and language-lower-bound parameters. It does not
directly state an impossibility theorem for `produce_raw`: that program takes
source certificates and returns arbitrary positive certificates, rather than
canonical normal trees. A fixed-rank readout from such evidence and an efficient
source-certificate encoding would be additional bridges needed to apply that
obstruction. They are not established here. Nevertheless, the external
all-rank recursion is no evidence that a fixed-rank total native producer over
all standard source codes is attainable. Its output growth and runtime may be
non-elementary; neither has a bound in this development yet.

The next contract therefore carries explicit finite resource data and uses a
bounded relational interface. A consistency refuter need not return a normal
form: it can propagate checked observations through a sufficiently resourced
computation and derive the terminal contradiction. Sufficiency and availability
of that resource on the intended finite-ordinal domain remain proof obligations.

## Remaining dependencies

1. **Construct bounded native computation and preservation.** Fix explicit
   resource data and a finite-ordinal relational interface for the concrete
   checker and transformation traces. Realize checked bounded operations and
   low-validity preservation by original PTS terms, retaining the original
   typed packets and dependent indices. Test an actual transformation at its
   computed endpoints without putting target validity into a premise. This
   is not an unrestricted native producer on every standard source code. The
   external family for all natural ranks does not settle native rank or guard
   placement, and the previous low-payload obstruction remains relevant.

2. **Justify sufficient resources internally.** Derive bounds for certificate
   construction and its required operations, and prove resource/history
   admission from the original accepted proof data. Cover all quantified
   proof/trace witnesses on the required finite-ordinal domain. A supplied
   successful history or a family of external fixed-budget results does not
   discharge the uniform internal obligation.

3. **Discharge the exact consistency sentence.** Prove the required sound
   internal one-way comparison from the intended typed-equality trace
   predicate to the admitted original checker. The existing external codec is
   reusable; comparison with the stated dependent-congruence presentation and
   its arithmetic trace formula remains separate. Eliminate the resource
   restriction and construct the closed original inhabitant of `J(NAT(C))`,
   with Hilbert/MM0 transport. External Bottom separation or a different coded
   consistency predicate does not identify that sentence automatically.

The source-format comparison can proceed independently of native construction.
The accepted gate includes exhaustive reports, recursive kernel checking and
pristine comparison. Goal 4 remains complete; goal 5 remains open.
