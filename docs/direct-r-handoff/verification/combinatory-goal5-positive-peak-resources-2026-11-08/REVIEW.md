# Base-resource review and next joint estimate

2026-11-08. Mathematical/source review of the five frozen modules. Fresh
acceptance is recorded separately in [COMMANDS](COMMANDS.md). The reviewer
authored PeakEnvelope and BaseResourceBounds; the review of TraceBounds,
FrameBounds and BaseResources is independent peer review.

## What the base proof establishes

Write `P(s)=16*(s+1)^5` and `E(k,s)=P^k(s)`. PeakEnvelope proves composition,
monotonicity and the explicit fixed-height estimate
`E(k,s) <= 2^(2^(s+3+3k))`. This is numerical iteration, not an internal PTS
inhabitant or a resource-admission assumption.

BaseResources proves the actual stage-zero substitution triple and stage-one
application have `PeakWork(E(2|d|+1,s))` under the existing input-only cap.
Every stored field contributes to peak size. The proof retains annotations,
arbitrary binder cutoffs, malformed certificate/term combinations, eager
children and failure. In particular, a rejected selected-head application
still computes and records its two literal substituted terms. Their data and
charges are bounded; rejection does not make that work disappear. Expansion
uses the actual witness target, and each child consumes strictly smaller
source-certificate data with an independently enlarged syntax cap.

TraceBounds gives volume at most calls times peak, and composes actual local
primitive charges. FrameBounds includes the atomic-result tags and failure's
encoded output. BaseResourceBounds combines those facts with the already
proved call and output bounds, concluding for normal substitution at stage
zero and application at stage one:

`run_resource, code_size(encoded history) <= E(2|d|+2,s) <= 2^(2^(7s+9))`.

No input checking, typing or successful result is required. The bound concerns
recorded data and the declared syntax-operation charges. It does not charge
serialization time or machine bits, bound native proof witnesses, or establish
the independent arithmetic domain. The input cap uses the documented numerical
label and syntax measures; it is not silently identified with binary length.

## Next merged gate: stage-one substitution and stage-two application

Keep both parameters of `E`. For an original input cap `s >= 1`, put
`Q=(4s)^s`. Existing output theorems bound every returned stage-one substitution
child certificate by `Q`; existing call theorems bound the complete call count
by `Q`. These are separate facts, not a combined work cap.

The next induction should retain this original `s` and `Q` while enlarging
only the current syntax cap. Structural substitution recursion follows the
original certificate. Expansion cubes the subject bound, and a selected-head
callback receives its actual returned head/argument certificates, both bounded
by `Q`, plus the literal substituted terms. The checked stage-one application
estimate then has depth bounded by `Q`, rather than by the enlarged syntax
size. Use `E(a,E(b,s))=E(a+b,s)` to compose those depths. Stage-two application
adds its expansion spine and one stage-one substitution call, so this design
does not force another exponential height merely to switch workers.

A deliberately generous **unproved candidate** is `B=s+Q+1`,
`K=8Q+8s+20`, with peak/local-charge cap `E(K,B)` and complete resource/history
cap `E(K+1,B)`. Constants and all actual frame/callback premises still require
the mutual worker proof. Conditional on that proof, the existing numerical
estimate and `Q<=2^(3s^2)` give the fixed-height bound
`2^(2^(2^(3s^2+7)))`. Neither this candidate nor a higher-stage bound is claimed
checked here. In particular, repeatedly inserting a cumulative history bound
as callback input would lose the intended separation.

## Higher stages and the source budget

Beyond this pair, loose raw recurrences do not decide feasibility. A large
returned neutral tree need not be an expensive callable; proposed Church
families must respect the actual retained expansion certificates before they
can prove a lower bound. No such obstruction is established by these estimates.

Retain the original formation judgments in Stratified's `AtomicSpec` and
`lambda_inputs_bounded`: entering a lambda body lowers the domain grade, while
the codomain grade and an expansion spine may remain unchanged. Higher-grade
profiles must distinguish active callable data from stored expansion evidence.
StageWork already transfers successful results, non-stage recorded data,
calls and primitive charges to the producer's conservative allowance. Full
resource transfer still needs an explicit bound for the stored stage labels.

The joint extension must then be compared with the supplied tower contract,
including native auxiliary witnesses. Independent `D` and `K(C)`, native source
admission and terminal separation, exact predicate/domain comparison, and the
consistency inhabitant with Hilbert/MM0 verification remain open.
