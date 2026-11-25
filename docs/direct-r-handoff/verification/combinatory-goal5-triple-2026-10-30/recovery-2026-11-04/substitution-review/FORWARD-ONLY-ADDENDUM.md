# Forward preservation versus bidirectional outcomes

This read-only addendum narrows the recommendations in `REVIEW.md`. Native
resource regularity and the proposed type/context observers are substantive
missing theorems, but they are **not prerequisites to the first compatible
function-head forward operational gate**. No new proof or checker was run.

## Exact existing evidence

`ResourceSubstitutionHead.source_expression` (22–24) is, with all literal
conjunction/unit structure retained,

    type(F) AND argument(ek,C,A) AND argument(eu,U,F),

where `argument(e,T,A)` retains both e and Compare(T,A). The target expression
(25) is `eu AND argument(ek,C,A)`. Therefore source validity supplies every
target component; the typeF and Compare(U,F) leaves can be discarded. No
observer theorem deriving typeF from eu is needed for that direction.

For a compatible frame, the argument child is already indexed by the literal
F=[A]=>B. `target_analysis` (56–61) constructs the actual target graph directly
from the two child analyses. Its premises are independent child analyses, not
target acceptance. `accepted_source_forward` (128–148) reconstructs the
compatible child classifiers from the source's real comparisons and builds
the target. That proof never invokes ResourceSubstitutionRegularity; its
extracted HF source-type check is unused in the forward construction.

In contrast, `compatible_evaluation` (63–74) invokes
`ResourceSubstitutionRegularity.analysis_type_guard` precisely to recover the
extra typeF check when eu is true. `compatible_checker_outcomes` (256–269)
uses this evaluation equality for the two outcome equivalences. This is where
the external regularity theorem supports the stronger reverse direction.

The existing native triple wiring already exhibits the same asymmetry:
`ResourceTripleResidual.rebuild_forward` (49–55) selects source components,
whereas `rebuild_reverse` (56–62) needs additional missing components.
The finite native adapters construct those components using type and diagonal
validity. Those completed bidirectional finite results remain valid; they do
not require every subsequent generalization to start with the same strength.

## Smallest honest native forward contract

For independently constructed matching child graphs, retain the literal
source/target residuals and ordered contexts. Construct both endpoint graphs
from an independent operation frame, derive the Boolean guards from actual
graphs/comparison traces, and build

    Frame -> Valid(source_residual) -> Valid(target_residual).

The forward Boolean proof is projection/reassociation. It does not need
typeF regularity, truth of a discarded self-comparison, or preservation of
rejected answers. Existing lifting, context-shape operations and graph guards
are relevant reusable components. Raw input generation may be an independent
source premise; output graph/generation/acceptance must be constructed.

Extending this to EVERY accepted source still needs real accepted-case
coverage. Externally, `accepted_source_forward:143` uses `code_eqb_correct` to
rewrite C=A and U=F. A native implementation cannot silently turn an arbitrary
Trace/Holds proof into judgmental C1 equality. It needs an actual compatibility
or shape-transport construction, or a richer independently generated driver
whose necessary compatibility is derived from the source checks. This is not
the same requirement as merely transporting Type.Valid across comparison:
type validity alone would not expose the required arrow/list shape or produce
the target graph.

The chosen source admission family determines the coverage obligation. A
uniform construction from generated raw inputs plus source validity could
avoid inversion of arbitrary Church graph inhabitants. An external theorem
or a supplied target frame is not that internal construction.

## Mandatory next work and stronger optional work

For the first forward gate, prioritize actual occurrence-slot substitution,
annotation/cutoff preservation, ordered target-context construction, compatible
target-graph production and validity preservation. Retain explicit failure
outcomes for any all-input operational program; a valid source must not lead
to failure. Invalid inputs may fail, remain false or become accepted, as the
checked revival example shows. Total raw operational coverage is distinct
from a claim that rejection is preserved.

Full native resource regularity, context-type observer preservation and
comparison transport for those observers can wait until a proof actually
needs to restore checks absent from its target, or to establish a stronger
typed interface. Bidirectional outcome preservation is such a use. Inverse
occurrence provenance is a different issue: retaining distinct source slots
may be necessary for forward construction without asserting backward validity.

For an eventual consistency argument based on transforming a valid initial
certificate into a forbidden final observation, forward validity preservation
is the relevant direction at each step. That observation is a proof-design
possibility, **not a proof that forward preservation alone suffices for the
specified original-PTS conversion, adequacy or internal-consistency target**.
Original source interpretation (including products and retained annotations),
the required typing/conversion invariant, internal progress/resource-bound
iteration and type-sensitive final separation are still independent obligations.
Some adequacy or conversion construction may later require inverse transport.
No claim is made that it can be omitted from the completed route.

## Note clarification

The current function-head PDF says the native driver "needs comparison truth
to transport resource-type validity" and context-type validity preservation.
That sentence overstates what is necessary for a forward-only first gate.
At the next combined note update, distinguish mandatory accepted-source
compatibility/graph production from the additional regularity/observer work
for a stronger reverse outcome interface. Preserve the explicit unresolved
original-PTS adequacy and internal-soundness boundary.
