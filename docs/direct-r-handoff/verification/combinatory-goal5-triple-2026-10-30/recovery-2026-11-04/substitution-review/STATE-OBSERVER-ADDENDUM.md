# Separate comparison-state consumers: an asymmetric refinement

Read-only review of the current sources; no native term, rank check or proof was added. This refines the earlier failed joint-state/validity-motive analysis. It is optional later comparison/regularity work, not a prerequisite to the first compatible forward substitution gate.

## Existing exact interfaces

`ResourceComparisonOperations.v:24–48` fixes Trace's four indices `(x,y,z,b)`, an elimination motive at **U4**, and fibre **U8**. `ResourceTypeAutomatonNative.v:109–136` defines `CanState : State -> U3` with its own predicate rank U2, and proves `step_guard_typed`: two actual `CanState` arguments produce `CanState(Step s t)`. This step closure **does not require Gen4**. It opens the output predicate before the two child state eliminations (119–128).

`classify_atom_beta` (63), `classify_pair_schema`/`classify_pair_beta` (65–75), and `state_canonical_typed` (131) provide the fixed-atom and pair endpoint computations. `classify_guard_typed` (151–168) derives state canonicality from actual Gen4 and already uses explicit Unit3 padding. `LowValidityRankPilot.v:102–131` supplies the correctly sorted padding type and its inhabitant; there is no implicit cumulativity.

## The right consumer is the smallest concrete probe

Proposed, **not yet checked**:

    observe_right : forall x y z b,
      Trace x y z b -> CanState(Classify y).

Use `P x y z b = Unit3 -> CanState(Classify y)` (expected exact U4), then apply the result to `star3`. Expected complete consumer type rank: U9, because its Trace argument has fibre U8. No Gen4 or Trace proof is put into this motive.

Its actual methods have the required data:

- **atom versus arbitrary y:** `atom_args` explicitly carries `y:C1` and `Gen4 y` (`Operations:27–30`). Apply the existing `classify_guard` to these fields.
- **pair versus atom t:** the right index is literally `atom t` (`31–34`). Use its fixed state canonical witness, with the checked atom computation.
- **pair versus pair:** the two child traces give the two padded right-state IHs (`35–42`). Remove padding with `star3`, apply the existing `step_guard`, then use the literal pair classification computation for the right endpoint.

Thus the source inspection identifies a complete local-method design for the RIGHT observer. It does not establish actual original typing of the assembled consumer: motive sorting, open-field endpoint conversions and the final Trace application still require a new checked module. Once proved, `probe_guard_typed` (`AutomatonNative:139–148`) could turn it into a canonicality guard for the right type/list checker without separately supplied Gen4.

## The unconditional left consumer lacks a method premise

The analogous left motive is rank-admissible and its atom/pair-pair methods have the same evident closure. But `pair_atom_args` contains **only two arbitrary C1 fields**, with no generation witnesses and no recursive traces (`Operations:31–34`). The actual constructor `pair_atom_trace_typed` is already proved for precisely those unrestricted fields (`ResourceComparisonPairAtomConstructors.v:17–27`). Its Boolean index is false; rejection does not cause the constructor to inspect either field.

Consequently this method would have to construct

    forall a b:C1, CanState(Classify(Pair a b))

from the two raw fields alone. `step_guard` cannot do so: it requires `CanState(Classify a)` and `CanState(Classify b)`, and there are no corresponding IHs. `classify_guard` cannot do so either without generation. The paired classifier is still the actual `Step(Classify a)(Classify b)`; it cannot be replaced by a chosen finite state merely because the comparator already knows that pair versus atom is unequal.

This is **missing information for the proposed direct fold**, not a proof that the left theorem is impossible. A separately established unconditional pair-classification observer, stronger independently generated input interface, or different observation theorem could address it. Supplying the desired left observer as a new field would merely assume this obligation. Adding generation fields would change the accepted trace interface and cannot be treated as a proof of the unchanged statement.

## What splitting does and does not solve

Separate consumers avoid having to return a conventional joint CanState-plus-validity package whose earlier encoding reached U5. They do not repair the asymmetric rejected-leaf interface. In particular the existing `ResourceComparisonGuards.guard_typed` (`Guards:24–29,147`) returns **Can2 b**, not source-code generation or state canonicality; `GuardMethods:29–30` deliberately handles pair/atom by the constant false canonical witness.

Restricting a future left theorem by `Holds b` changes the contract and needs its own exact-rank false-case argument. One must not simply use Rocq ex falso as an internal elimination into CanState: the actual `Bottom` is `Pi X:U0.X` (`DirectRCommonCodes:113–124`), and the existing `DirectRLogic:221–224` explicitly proves only a particular negative flat ex-falso interface. No suitable general higher-rank false eliminator was verified in this review.

Also, even two proved state guards would only supply canonicality, not `Holds b -> (Type.Valid x -> Type.Valid y)` or literal classifier/shape equality. Those comparison-validity methods remain separate. The right-state probe is useful bounded progress, not a completed regularity consumer, native substitution driver or consistency argument.
