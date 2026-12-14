# Candidate interfaces for the remaining native producer

7 November 2026. The four core `Good` interfaces below now pass
[normal-library fresh acceptance](../combinatory-goal5-conditional-observation-2026-11-07/acceptance/final.json).
The [source](../../../../theories/self_consistency/ResourceConditionalObservations.v)
has 27 closed public reports; all 29 source versions and 30 objects match.
Fresh build 58.450s, complete recursive VM 27.207s and both pristine stages
pass; assumptions match pristine and all 2329 prior proofs are preserved.
[Commands and retained attempts](../combinatory-goal5-conditional-observation-2026-11-07/COMMANDS.md).
The broader producer discussion remains a mathematical rank calculation and
design sketch. This is a separate gate from the three failure-re-entry modules.

Initial pilot source: `_build/resource-failure-reentry-20261107/conditional-pilot/ResourceConditionalObservations.v`,
SHA256 `6667d1b9dec9da888031eddda97f949274b4fa999fc9a3cb9a608f86bd0dde45`.
Attempt `checks/02` exits0, with 0.480407 seconds in the driver and all eight
explicit assumption reports closed. Its actual completed tool session 95134
was retrieved and recorded in `checks/02/tool-retrieval.json`. The isolated
object hash is `98b1156668c948b021fbec27694868bf24dd272ec565e7f59e60ea4d6243b089`.
The 143 authenticated source/object pairs are a dependency pool, not an exact
closure count. Live proof/configuration/Git preservation checks pass. Attempt 01
is retained as a version-banner setup failure before any proof compiler; the
runner's version check was corrected before attempt 02. That initial pilot was not a fresh
recursive-kernel/pristine audit and was not part of the 95-declaration,
112-source acceptance gate.

## A smaller successful-observation package

Write `B = Bool : U1`, `T/F` for its two points, and retain the literal
`Holds(b) = b U1 Top Bottom : U1`. For `P : U0`, consider

```
Good_P(b) = Pi Q : B -> U2. (P -> Q T) -> Q F -> Q b.
```

The exact fibre rank is **U3**. The predicate type `B -> U2` and the true
handler type `P -> Q T` have rank2; quantifying either contributes rank3.
Consequently `Pi state:C. Good_(P(i,state))(Eval e_i)` has exact rank4 for
`C:U3` and low `P(i,state):U0`. This fits the old Analysis4 motive without
putting a rank5 Church pair of `Can2` and conditional work in that motive.
The payload must remain `P:U0`: it cannot contain an actual output `C:U3`
or a state function. Independently computed operational data and the next
guarded suffix still have to be supplied outside this low semantic payload.

There are two direct consumers:

```
guard g Q qt qf = g Q (lambda p:P. qt) qf

work g = g (lambda z:B. Holds(z) -> P)
           (lambda p:P. lambda h:Holds(T). p)
           (lambda h:Holds(F). h P).
```

The second motive has exact rank2. Its false handler uses the literal
`Holds(F) =beta Bottom0` and eliminates only into `P:U0`. The results are
`Can2(b)` and `Holds(b) -> P`. Their complete universally quantified types
have rank4. No high Analysis or high falsity follows.

There is also a rank4 conjunction map. Given `g:Good_P(b)`, `h:Good_R(c)` and
`f:P -> R -> S`, open the output fields `Q:B->U2`, `qt:S->Q T`, `qf:Q F`.
Its body is

```
g (lambda x:B. Q(and x c))
  (lambda p:P.
     h (lambda y:B. Q(and T y))
       (lambda r:R. qt(f p r))
       qf)
  qf.
```

Both motives have exact rank2. The implementation's `and T c` is an explicit
eta expansion of an arbitrary `c`; it is not silently identified with `c`.
The inner two cases use only `and T T =beta T` and `and T F =beta F`.
The outer false case uses `and F c =beta F` even for opaque `c`. Thus no eta
rule is needed.

This does **not** give an automatic upgrade from unrelated
`Can2(b)` and `Holds(b)->P` to `Good_P(b)`. The straightforward motive
`(Holds(z)->P)->Q z` has rank3, beyond Can2's exact rank2 elimination.
The six source-rule methods must construct the enriched invariant directly;
in particular the selected case and recursive operational state still need
their substantive proofs. The sketch only removes a particular packaging
obstacle. It does not show that all those methods exist.

## Computed outputs and displayed indices

The existing `BranchingCarrier` has a U1 raw fold, while its Gen4 predicate
has fibre U6. Source-substitution and selected consumers separately produce
generation at a displayed output index and extract an actual data value by a
Church fold. Their constructor beta equations identify these values on actual
constructors. They do not identify them for an arbitrary open graph witness.

If extraction is `extract h`, opening a target generation algebra asks for
`P(extract h)`. A graph motive indexed only by the displayed source/output
codes supplies `P(displayed_output)`. Merely raising its allowed sort does
not introduce dependence on `h` or prove the missing agreement. An arbitrary
neutral `h` also makes a general literal beta equation unavailable. A specific
internal equality/observation theorem or a changed producer interface is
needed; no general nondefinability result is asserted.

Guard-independent homomorphic transformations are different: opening the
result carrier's `X:U1` permits a witness-independent raw map `f:C->C` and a
generation motive indexed by `f x`. A stateful stream worker does not follow
by the same argument. The candidate state function `C->X` has rank4, outside
the raw carrier's U1 fold. That observation excludes this direct fold, not
every possible representation or implementation.

The selected adapter's current general typing theorem takes closed
operational inputs and an open low-failure context. This is a theorem/API
boundary; it is not an impossibility claim about typing open selected
constructors.

## Coupled continuation output

A producer can avoid separately extracting an index and its proof by calling
one continuation with the actual value and its evidence:

```
Pack4 = Pi R:U0. (Pi x:C. Gen4(x) -> R) -> R.
```

Its exact rank is **U8**: the continuation has rank7, from the rank6 Gen4
argument, and binding that continuation adds one. This is a genuine option
for coupling data and generation; it is not a result of the present
Analysis4/Gen4 motive. A corresponding sufficiently strong source induction
interface could carry it. Stronger generation for literal constructor-built
input codes can be constructed independently by the same external structural
recipe used for `generation4`; that fact alone supplies neither native
generation at arbitrary internal inputs nor reusable worker outputs.

This rank8 calculation for the one-value package excludes scope and other
operation evidence. For
example, adding `Scope(x):U12` to the continuation makes its rank13 and the
package rank14. Each complete state must be calculated from its actual
fields. Keeping a high guard as an explicit method input is also different
from quantifying a changing guard inside a low recursive motive.

The outstanding recursion question is whether the continuation returns the
*same sufficient interface* on the actual suffix/output that the next call
consumes. A one-shot stronger source fold that returns only weaker generation
does not establish this. Nor may a packet assume a desired operation graph,
target Analysis, or an agreement with a separately displayed endpoint.

## Smallest decisive tests

The closed native `Good` definition, the two consumers and the conjunction
map above passed the small isolated type/rank test, universally over open
Boolean/payload arguments. This must not be reported as six-rule closure or a
uniform worker. The next semantic test should construct an actual source-rule
method rather than another bare graph definition.

For the raw producer, the decisive state test is a continuation-based stream
step whose actual returned suffix can be passed directly to the same second
step under the same guard interface. It must cover arbitrary inhabitants of
that interface, preserve an opaque selected certificate and ordered use log,
and prove the two-step constructor equations. Its type must exhibit both the
chosen stronger source evidence and how it is independently initialized.
A finite quoted example, a separately assumed graph at the desired result,
or a first step that needs a stronger guard than it returns would not settle
this boundary. This remains a representation/closure problem, not a routine
consequence of external raw totality.
