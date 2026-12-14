# Retain the ambient tower

The previous prefix-motive boundary remains correct. This gate bypasses it:
restriction reuses the whole supplied tower rather than constructing a smaller
one. All terms use original annotated `Syntax.Term nat n`, `Typing.typ` and
`RankSorts`, with beta conversion only. No prior proof source changes.

## Domain and restriction

Let `C` be the existing binary-code carrier, `Num` its independent number
guard and `Tower(h,B)` the existing joint native power/tower graph. Define:

- `Cap(h,c)` by the independent clauses `(0,1)` and
  `(h, BitOdd(h))` for positive h;
- `Le(p,c)` as transport of U4 predicates along the existing literal successor
  graph, with reflexivity, single-step and transitivity terms;
- `NLe(q,p)` as the negative package of `Num(q)`, `Num(p)` and `Le(q,p)`;
- `D(p) = (forall h c B. Num(p) -> Cap(h,c) -> Le(p,c) ->
  Tower(h,B) -> Bottom) -> Bottom`.

`Le` has fibre U10, `Cap` U8 and `D` U12. The native restriction term takes
`NLe(q,p)` and `D(p)` to `D(q)`. It changes only the number guard and order
certificate. A beta theorem proves that height, cap, endpoint, cap certificate
and tower certificate are retained literally. Native order transitivity and
restriction have the same interfaces after every application; repeated
restriction neither lowers the observer nor changes the resource graph.
No source-checking, normalization or soundness conclusion occurs in D.

Uniform external constructions give actual original typed terms for every
standard number/order/cap certificate and every standard supplied domain
certificate. These are not native all-number totality theorems. In particular,
external agreement with the exact-height domain does not prove native domain
or arithmetic-order comparison.

## Resource consumer and operational state

The original graph's U8 motives admit the common motive `X -> X` for X:U7.
Power zero uses one application of f; power successor composes the previous
action with itself. Tower zero uses two applications; tower successor uses
its power child's action. The native iterator is typed for every native graph
witness. Four checked open beta schemas transfer to arbitrary original
payloads by original substitution; induction proves that every standard
power/tower witness executes exactly its endpoint count B. This is uniform
beta agreement, not a collection of finite examples.

`run` opens D in its negative continuation, executes that iterator, and passes
the original supply and resulting state to the consumer. `restricted` does
this at a smaller admitted input with the unchanged consumer interface.

For an independent invariant `P:C -> U4`, the actual state is
`forall R:U6. (forall x:C. P(x) -> R) -> R`, of exact rank U7.
The state constructor, map, map beta law, tower loop and domain consumer are
native typed terms. Map takes a code transition and its **one-step**
preservation proof; these are explicit generic library parameters and are
not included in D. Instantiating them with the full source-checking machine
has not been done and is not implied by this library theorem.

The state does not contain the existing U6 generation guard. Adding that
field to this particular CPS package raises it to U8, whose endomorphism
has rank U9 and cannot instantiate the current U8 graph motive. This rank
calculation explains an actual interface constraint, not an impossibility
result for another invariant, representation, or independently stronger
resource graph. A successful machine design must account for generation
explicitly, including preservation under any destructive operations.

## Numerical resource transfer

The external supply is `p <= 2*h+1 /\ trace(h,B,xs)`. It is externally
equivalent to the previous exact-height specification and implies
`tower(floor(p/2),2) <= B`. Restricting to q<=p retains the same h, B and xs.
The previously proved source/auxiliary resource comparison therefore
continues to hold, including the same fixed finite-exception allowance F.
The bound `max(B,F)` is at most `B+F`; finite original syntax for F initial
applications followed by the supplied iterator has count exactly `B+F`.
This is not a new bit-runtime claim, an implemented source machine, or a
native proof of the numerical comparison hypotheses.

## Source map

- `PositiveNormalizationNativeTowerOrder.v`: independent order and cap.
- `PositiveNormalizationTowerSupply.v`: external supply/resource transfer.
- `PositiveNormalizationNativeTowerSupply.v`: native D and restriction.
- `PositiveNormalizationTowerSupplyRealization.v`: standard native witnesses.
- `PositiveNormalizationNativeTowerIteration.v`: native iterator.
- `NamedOpenBeta.v`: successful open assembly and substitution of beta schemas.
- `PositiveNormalizationTowerIterationRealization.v`: beta/count agreement.
- `PositiveNormalizationNativeTowerConsumer.v`: D consumer and U4 invariant state.

All paths are under `theories/self_consistency`. [Verification](CHECKS.md)
and the [remaining route](NEXT.md) separate this completed resource-interface
gate from the unfinished native-domain/soundness stage.
