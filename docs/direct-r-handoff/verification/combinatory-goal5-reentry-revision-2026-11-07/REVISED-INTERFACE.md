# Low observations after the re-entry obstruction

7 November 2026. This is a revision of the output interface, not completion
of native iteration or an internal consistency proof. The three additive
modules below pass [fresh dependency-closure acceptance](acceptance/final.json):
96 public declarations closed,55 sources/56 objects checked, with complete
recursive VM checking and exact pristine assumptions. The separate document
audit and all commands/results are in [COMMANDS.md](COMMANDS.md).

## What is constructed

The old counterexample and its proof remain unchanged. In an open
`h : Bottom0` context, raw source Analysis and its unchanged low Valid need
not supply a same-classifier target Analysis4. External accepted-input
substitution and consumers of independently compatible inputs remain valid.

[ResourceAnalysisObservations.v](../../../../theories/self_consistency/ResourceAnalysisObservations.v)
retains the literal six Analysis/Arguments rules, indices and independent
operation guards. Only the two result predicates change from U4 to U0.
Call the resulting interface Obs0. Its fibres still have rank12: the guard
payloads have not become low types. Both the term and argument interfaces
have actual original-PTS typings at arbitrary native indices.

`literal_lowering_typed` maps the actual closed Analysis4 family to the actual
closed Obs0 family. It pads each low predicate P by `Unit3 -> P`, of exact
rank 4, and removes each recursive padding with `star3`. The generic lowering
type has rank13. `literal_abort_typed` constructs Obs0 from low Bottom by
opening the target algebra first, then applying h to its U0-valued result.
Its generic type has rank12. Neither term reconstructs an old Analysis4
witness or assumes a computed target witness. These facts explain precisely
why the earlier high-output obstruction does not apply to Obs0.

[LowValidityObservations.v](../../../../theories/self_consistency/LowValidityObservations.v)
uses the literal existing Holds Boolean interpretation. It constructs
`Can2(b) -> Bottom0 -> Holds(b)`, with full quantified type in U4 and exact
true/false beta equations. Observation maps `Holds(x) -> Holds(y)` are in U2;
composition has full type in U3. Failure propagation still requires an
independently supplied refuter and target canonicality. It supplies neither
of those hypotheses from a raw code.

[WeakHeadBottomSeparation.v](../../../../theories/self_consistency/WeakHeadBottomSeparation.v)
provides a type-sensitive external target criterion. A finished weak-head
term in a context whose variables have sort classifiers cannot have a
variable classifier. Consequently a closed original `t : Bottom0` has no
finished probe `t X : X` in `X : U0`. This uses actual original typing,
conversion, preservation and the actual weak-head evaluator, without invoking
normalization. The identity probe does finish at X, with classifier U0;
its result cannot be used as if it had classifier X. The theorem does not
prove that probes terminate, or construct an internal separation inhabitant.

## Why this is not re-entry yet

Obs0 can only instantiate its result predicates at U0. With `P(i) : U0`,
the natural validity-aware motive `Valid(e_i) -> P(i)` has exact rank 2.
Target Can2 has rank 3. Thus the existing validity and canonicality consumers
cannot simply be reused on Obs0, and lowering an Analysis witness is not an
iteration theorem. The complete graph type being in U12 does not enlarge
its allowed elimination motives.

Other short cuts do not discharge this issue:

- Raising validity and result motives together leaves the direct conditional
  motive two ranks above its result predicate. This calculation only excludes
  that direct fold; it is not an impossibility theorem for every staged or
  continuation-based encoding.
- Permitting an arbitrary output resource classifier alone does not fix raw
  structural failure: ResourceSubstitutionFailure excludes every context/
  classifier/residual analysis of its literal output certificate, while the
  source residual is false. It does not quantify every other certificate for
  the target term.
- Original object typing alone does not select a coherent resource witness.
  The current resource rules reject products and all but one selected sort,
  ignore lambda annotations as typing premises, and have occurrence-ordered
  classifiers. Their accepted certificates cannot be silently identified with
  arbitrary original-PTS typing derivations.
- A generic observer `q : C -> Bool` has rank 4 for the actual branching
  carrier C:U3; quantifying it raises the full type to rank 5. The old C:U2
  rank calculation does not apply to this carrier.

## Next experiment and its acceptance criterion

Test a conditional observation interface in which the condition is built into
the algebra rather than substituted as a supposedly low predicate:

```
K_P(i) = Valid(e_i) -> P(i),       P,Q : indices -> U0
CObs(i) = forall P,Q. Methods(K_P,K_Q) -> K_P(i).
```

Here Methods means the actual independent Analysis/Arguments rule table,
including its operation guards, with both recursive premises and each rule
conclusion replaced by the conditional predicates. This is a design, not a checked definition. Calculate
its complete ranks with the real carrier, streams and guards before building
additional worker wrappers. In particular, a varying cutoff, replacement or
stream `z : C` cannot simply be abstracted inside a low P: `Pi z:C. ...`
has rank at least4 because this C has rank 3. First exhibit the actual
application/substitution algebra with varying state already indexed, or a
separate treatment that stays within the allowed rank. Defining or lowering
CObs without this algebra would repeat a predictable obstruction.
This is specifically a constraint on the U0 result predicate: the old
Analysis4 can instantiate `Pi state:C. Valid(e) -> P(i,state)`, which has
exact rank 4. State by itself does not obstruct that old-source fold.

The unresolved simultaneous information is sharper. Supplying child Can2 as
an extra input also stays within rank 4, but does not construct that input.
The ordinary Church/CPS bundle which produces both canonicality and the
conditional result,

```
Pi R:U4. (Can2(Eval e) -> (Valid(e) -> P(i,state)) -> R) -> R,
```

has rank 5, even before an outer state parameter. The existing
ResourceSubstitutionWalkResidual.Bundle uses this rank 5 pattern. Analysis4
cannot use this direct combined motive. This excludes that particular bundle,
not every guarded or continuation-based treatment. The next contract must
explain how child guards are independently available without silently adding
the rank 5 result or an unproved output guard to its premises.

Opening the output algebra before consuming the source may avoid materializing
a high target graph in a low motive; it does not itself prove closure.

Reuse the existing U5 Walk/Arguments algebra for the compatible branch: state
is already indexed, and adding a rank 2 work field
`Valid(needs) -> Valid(source) -> P(target)` to its canonicality bundle does
not raise its rank. Existing application/cons validity splitting and guard
extraction supply the relevant wiring. Reproving only that compatible case
would not settle the new question. The selected-input clause still requires
an independent analysis of the replacement at the expected classifier.
The first new obligation is therefore failure-capable actual worker coverage,
with refuted low validity used only after the low output algebra is opened,
and evidence suitable for the next step. Do not assume a high Walk certificate
in the failure branch or count the existing compatible consumer as coverage.

The decisive test must construct an actual transition from independently
supplied source evidence and source validity, retaining literal computed
subject, proof, ordered use log, suffix, context and classifier indices. It
must return the same conditional interface for another step, derive or retain
independent Boolean canonicality at every required residual, and prove the
actual output equations and scope. In particular, conjunction validity
elimination requires child canonicality: a recursive hypothesis
`Valid(e_child) -> P(child)` does not supply it, and canonicality of the parent
conjunction does not alone expose canonical children. Name the independently
obtained child guards and include their complete ranks in the algebra test. No constructor may assume the desired target analysis, validity,
worker result or re-entry theorem. Check the previously failing false-source
example as well as accepted cases. A lowering map or a closed example alone
is insufficient. If the full conditional motive again exceeds its permitted
rank, record the precise typed obstruction before extending the worker.

In parallel with that contract, specify its use for all six original typing
rules: sorts at arbitrary ranks, variable lookup, annotated products,
annotated abstractions, dependent application (including substitution in the
classifier), and conversion including binder/annotation reductions. These
are obligations, not covered cases of the current resource checker. The
weak-head probe criterion determines the type information that must survive.

## Remaining combined stages

1. Establish this validity-aware closure or identify its precise obstruction;
   then finish standard worker realization, actual output extraction, scope,
   native assembly and repeated weak-head use under a justified invariant.
2. Establish an invariant for the six original typing rules and conversion,
   prove probe termination, and internalize the type-sensitive separation and
   uniform soundness argument. The external separation criterion above does
   not supply internal soundness or termination.
3. Construct the exact closed original consistency inhabitant `J(NAT(C))`
   with the fixed typed-equality predicate and transport it through the
   completed Hilbert/MM0 correspondence.

No route here imports Pakhomov set theory or EA. Goal4 remains complete at its
separately checked foundations; goal5 remains open. No Agda or MM0 source is
changed by this experiment.
