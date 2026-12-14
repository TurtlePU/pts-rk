# Reassessment: coverage before an executable interpreter

7 November 2026. This supersedes the ordering, not the checked theorems, in
the preceding producer plan. Goal 4 remains complete; goal 5 remains open.

The target is the particular negative sentence `J(NAT(C))` in
[README.tex](../../../../theories/self_consistency/README.tex), with the
specified predicate-only consistency formula and finite-ordinal domain.
It does not demand an internally returned normal form. Indexed relations may
therefore pass their literal output indices to the next logical consumer.
Agreement between an arbitrary Church graph's displayed index and a separate
extraction fold is necessary for that executable implementation, not a proved
prerequisite of every consistency proof. Existing `LookupHistory.soundness_typed`
already illustrates indexed composition without extraction. Its standard
history realization remains external.

This does not make history existence optional. The original checker trace is
not a normalization history. Requiring a supplied successful history would
weaken the target unless the admitted original proof data internally supplies
it, or a suitable negative/CPS replacement. Resources must remain independent
of rejection, normalization and the desired soundness theorem.

## The next quantitative gate

Use the actual existing unchecked worker and the original tree-node count:

```
walk k M d stream = Done out used rest
  => size(out) + mass(rest) <= size(d) + mass(stream)

contract_beta body input = Rewritten output used
  => size(output) < size(input).
```

The stream inequality charges opaque replacement certificates and their full
classifier labels, and cancels the actual intermediate suffix between visits.
Reading a list has exact size `1 + 3*length(qs) + mass(qs)`. Removing the
lambda/application frame makes the root decrease strict. No acceptance or
target analysis is needed for this decrease. It is an external theorem about
the literal computed output, not another assumed compatibility condition.

Combining this with the already checked accepted-input preservation gives
`accepted_whnf`: every accepted resource certificate makes the original
`RkEval.whnf` finish with fuel equal to its initial certificate size, retaining
an accepted endpoint certificate and the original resource classifier. This removes the
supplied-schedule premise on that auxiliary domain. The old type-sensitive
probe separation then refutes an original Bottom candidate whenever its probe
has such an accepted resource certificate. This does not construct that
certificate from an original typing proof.

Source status and final checking are recorded separately in the gate's
commands and acceptance evidence; this design document is not that evidence.

## Remaining dependency order

1. **Original-proof coverage and the exact predicate.** Fix the concrete
   typed-equality proof format required by `C`. A sound internal translation
   from its accepted traces to existing six-rule Bottom certificates suffices
   for refutation; full equivalence is not required. The existing format's
   untyped beta equality intermediates cannot simply be renamed typed equality. In parallel,
   define a source-context/classifier-sensitive invariant that supplies the
   needed probe resource evidence or an equivalent negative observation.
   Test product formation, dependent application and conversion first, with
   actual declaration lookup and annotations. The current auxiliary checker
   rejects products, singles out one sort and ignores lambda annotations;
   its six resource clauses are not the six original typing rules. Stop or
   revise the interpretation if this pilot fails, before expanding an evaluator.
2. **Uniform internal soundness at the stated resources.** Internalize the
   quantitative descent and type-sensitive terminal separation and construct
   all original-rule methods. Supply adequate resource/history evidence from
   the original admitted inputs, including recursive handoffs. Indexed
   relational composition is allowed; a separate executable extractor is an
   implementation choice. A bound in auxiliary certificate size is not yet a
   bound in the original binary proof length, a native termination term, or
   a machine runtime bound.
3. **Eliminate resources and transport the exact conclusion.** Discharge
   auxiliary admission/capacity premises on the fixed finite-ordinal domain,
   obtain the actual closed original term `J(NAT(C))`, and apply the completed
   Hilbert/MM0 correspondence. External standard-code agreement does not
   replace the internal predicate/domain comparison.

Steps 1 and 2 have independent preparatory work; neither waits for general
extraction. Their final coverage and soundness contracts must be proved
together. There is no claim here that the outstanding adequacy pilot is solved
or that goal 5 is already known attainable by this particular invariant.
The [next coverage pilot](NEXT-COVERAGE-PILOT.md) fixes the dependent source
spine, exact constructor methods and concrete pass/stop criteria.

## Keep the low observation experiment in scope

The accepted `Good_P(b)` core has fibre U3 for `P:U0`, and quantifying a C:U3
state produces a U4 motive. Its guard, conditional and conjunction terms are
proved. But `Bottom` and `Holds` have rank1, and any product type has rank at
least1. Thus P:U0 cannot itself carry these propositions, a function-valued invariant,
raw C outputs or Scope. It can deliver an already opened low result; a useful
source-sensitive payload and its clauses are still missing.

A version allowing P:U1 appears to retain fibre U3, but is only a design
observation in this gate. Its conditional consumer needs an explicit
`Bottom -> P` handler (identity suffices for P=Bottom). Uniformly assigning
Bottom to every true raw-analysis leaf is impossible: accepted constant/nil
leaves are true. Any useful payload must depend on source typing or the
opened continuation. The failed Can2 motive for a generic guard/work upgrade
is a limit of that construction, not a nondefinability theorem. Defer further
generic packaging until the source-adequacy pilot specifies what it must prove.
