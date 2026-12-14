# Next native gate after zero-cutoff chains

This is the next implementation contract after the eight frozen iterated-lift
modules. Their fresh audit status is recorded separately in COMMANDS.md; this
plan does not assert any of the new obligations below.

## Available exact interfaces

`ResourceAnalysisLiftChain.Chain s k u v q D E A p` is independent operation
evidence, with no endpoint Analysis/Gen/Valid field. The actual endpoint and
Generation consumers have full type rank17. The standard Coverage theorem
constructs one literal p before all k, then actual chains, consumer applications
and original scope witnesses at `Transform.lift_term k u` and
`Splice.lift_context k D`. The selected theorem retains the exact supplied q,
ordered singleton use log and untouched suffix. This does not produce a chain
from arbitrary Gen/Num or extract semantics from arbitrary Selected witnesses.

## First concrete obligation: finish the variable/source interface

Add a new unselected-variable operational clause. Reuse the EXISTING genuine
`ResourceSourceLiftIndex.Lift k j i` in the reverse *index position*: it records
`shift_index k j = i` on standard constructor traces, covering the
unaffected/decremented cases without a new native inequality oracle. No
arbitrary-inhabitant no-junk theorem is inferred. The clause has source `Var i`, output
source `Var j`, proof `rvar A` unchanged, empty use log and identical input/rest
stream. Its only data evidence is that index operation plus independently
supplied Gen A/stream; derive endpoint generation using Index.generation.
Standard coverage must connect `Transform.push_other` to this chosen inverse
index witness and to `walk_variable_other`. No source/output Analysis is a
constructor field. Constant and empty-list clauses are then straightforward.

At the same time fix the source-operation signature before adding a lambda.
A useful independent annotated relation is `Subst k v M M'`, where v is the
CURRENT already-lifted replacement. The selected variable returns v; an
unselected variable uses the index clause above; Pi/Lam recurse on the
annotation at k,v and the body at successor k,v', with an actual
`ResourceSourceLift.Lift Zero v v'` edge. App recurses on both source children.
Standard coverage starts v=`lift_term k u` and proves the exact original
`subst_at k M u`, including every annotation. This local one-step design avoids
requiring a second total native producer for an iterated raw lift.

This source relation must cover Pi and arbitrary annotations even though the
resource proof worker rejects a product subject and never visits annotations.
An annotation occurrence consumes NO replacement-proof slot. In particular,
one cannot demand a replacement resource Analysis merely to transform an
erased argument's annotation. Raw source generation/scope and resource Analysis
are different invariants. Derive output Gen from the actual source relation;
prove scope separately from genuine input scope/index bounds, never from Gen.

## Extend the operational mutual traversal

Use new Walk/Arguments families, retaining k, source, input proof/stream,
output proof, use log and rest, plus the independent substituted-source indices.
Do not relabel the existing selected-only Arguments as general. App visits its
function first, then the repeated argument-proof list at the SAME argument
source; each child's exact rest is the next input. Cons constructs `rcons` and
uses actual plain-list Append for logs. Lambda increments k, preserves the
proof abstraction constructor, and uses the annotation source operation without
consuming a proof. Existing Selected/Lists consumers can be reused only through
actual instantiated algebras; a callback assuming target Analysis is not an
implementation. Standard coverage must identify the exact `walk`/`walk_list`
Done result and arbitrary untouched suffix, not choose an output via
`infer_complete`. Failure tags remain explicit and distinct from false residuals.

## Semantic consumer and rank gate

Compatible occurrence inputs provide independent base replacement Analysis at
its actual label A, its residual p, and the chosen chain for that occurrence.
Apply the current consumers to obtain the lifted replacement Analysis; do not
store it as a target premise. Native ordered context-splice certificates must
mirror `Splice.splice`, including binder Bound/Outer laws. Construct target
Analysis recursively, then forward the SAME U1 validity predicate from source
validity and the consumed replacement validities. Literal-label compatibility
is a useful restricted interface; arbitrary accepted-source coverage additionally
must derive those agreements from actual comparison truth. Can2 is not truth.

Keep data/source generation and semantic consumers separate initially. Current
Selected/Arguments motive6 cannot directly eliminate into Analysis fibre12;
for an Analysis(base)->Analysis(target) semantic fold, motive13 is the proved
starting pattern. If a new method stores a Chain of fibre16, that method's type
has rank at least17 and the outer family at least18 (full consumers at least19).
These are formation constraints, NOT a checked upper bound for the new mutual
encoding. Check all new complete types explicitly; open output algebras and use
inhabited exact-rank padding where appropriate. Avoid bundling several high
results into a higher-rank product merely for convenience.

Success is an actual original-PTS program constructing the exact target graph,
with output generation/scope and standard computational agreement. Neither an
external Prop theorem, a postulated compiler callback nor a supplied target
Analysis/Gen/Valid certificate closes that gate.

Preserve the existing boundaries: naive rejected sources can become accepted;
structural failure differs from a positive graph with false residual; context
order must follow the splice; enclosing-binder literal-classifier preservation
is false for this unchanged checker. General reverse regularity is not required
for the first forward compatible gate. No general substitution, finite-schedule
reentry, original-PTS adequacy, Bottom separation or internal consistency follows
from the chain milestone alone.

## Continuation discipline and first command

Keep the current1801 proof sources unchanged. Add new modules for the next
obligation; reuse exact symbolic templates, existing index/lifting consumers
and original typing. The live archived dune-project collision persists, so use
source-only incremental snapshots with the unchanged pinned check-rocq-dev.sh.
The warm feedback caches are not fresh assumption or kernel evidence. Review
the dependency closure and full public declaration inventory before choosing
fresh stage budgets; retain all source/Git/pristine and full recursive VM gates.

First read the exact variable equations and index constructors:

```bash
rg -n 'push_other|walk_variable_other|Definition (zero_args|bound_args|step_args)|Theorem (generation_typed|step_typed)' theories/self_consistency/ResourceSubstitutionTransform.v theories/self_consistency/ResourceSourceLiftIndex.v
```

Then construct and check the unselected clause, its actual generation consumer,
and standard inverse-index realization before adding a lambda or changing the
scope of the existing selected-only Arguments family.
