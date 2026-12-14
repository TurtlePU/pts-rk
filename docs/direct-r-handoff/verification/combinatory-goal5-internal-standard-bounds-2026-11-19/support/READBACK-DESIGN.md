# Next: use the fixed Standard chain for readback

S constructs/eliminates the six source helper models and initializes R's
joint induction from the source's exact node count. FixedStandardRecovery
returns the same actual Standard plus original destination Scope and a code
envelope; destination capacities depend only on n,t,j. UniformStandardBound
also eliminates the four destination models. S acceptance is pending.

The existing ConstructedStandardReadback.from_point already constructs six
trace models, then returns bounded original/normalized models and an actual
ReadN certificate from a common Standard chain and a Normal target. Its
syntax/normal/storage bounds are fixed elementary expressions in that common
carrier. Reuse it; do not repeat Standard-to-readback induction.

The missing link is preserving the literal Normal / AtomicNormal fact when
recovering Standard into the data-sized chain. ShapeModelRecovery handles
certificate shapes, not these raw-term predicates. Check current sources for
a reusable result before adding one.

A small joint raw-term-code induction can recover Normal and AtomicNormal
from a source normalized model into an arbitrary destination normalized model,
given actual destination Scope and a bounded Scope query. The atomic step
comes first; Normal's atomic wrapper invokes that step at the same raw code.
Strict binary children use the induction hypothesis. ScopeViews gives the
destination child scopes, including both lambda/product annotations.
ScopeModelRecovery already reuses StructuralCallBounds.first_call/second_call
to keep every child Scope query below the parent's D, including binders.
Use the same query invariant; using the full destination original carrier as
the field bound would force a larger normalized carrier than a common chain
and lose the desired estimate.

Bound Normal/AtomicNormal query heads from n,t<=D (obtained from the bounded
Scope query), using a fixed sum of their actual query constructors at D,D.
For a common destination chain C, choose C to cover both StandardRecoveryCapacity
and that normality allowance. Obtain the global D from S's actual output
Scope-query bound (raw n t j), not from any old source-model carrier.

Then assemble HistoryStandardOutput.point C n t u with the actual Standard
count j and recovered Normal, and call ConstructedStandardReadback.from_point.
Existing UniformReadbackRecovery can port a bounded ReadN certificate into
another fixed original/normalized model using raw-field and certificate-code
bounds. Construct/eliminate the common chain and retain only data-sized bounds.

After fixed Standard/readback, original binary-source resource coverage,
bounded joint typing/naturality, literal source bounded soundness and the EA
cut still remain. No Normal acceptance, termination or source soundness is
assumed by this plan; a Normal target remains an input to this bridge.
