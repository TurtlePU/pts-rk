# Stage-zero substitution: accepted construction

This gate continues the [accepted beta-return component](../combinatory-goal5-positive-native-2026-11-08/CONSTRUCTION.md).
The [protected setup](SETUP.md) preserves all 2346 prior proofs. The final
twelve modules pass [fresh acceptance](acceptance/final.json), including complete
recursive kernel checking and exact fresh-pristine assumption agreement.

## Checked external execution and size

`PositiveNormalizationSubstitutionHistory` gives finite mutually recursive
histories for all three actual `reject_app` substitution workers. It records
success and failure, including the distinction between argument failure and
an actual rejected normal-head application. Its separate target history
computes the literal weak-head target, including failure. History soundness,
completeness and iff agreement cover every original scope and binder cutoff.
No history constructor assumes a whole-worker equation or output checking.

A successful return already implies that the source certificate checks true.
This follows from the actual matched source shapes and successful recursive
visits. No source typing, source-check premise or replacement validity is
needed for that fact. Replacement checking then suffices to derive checking
and traces of the successful output; the W result also retains the literal
substitution/target square. Operational failure does not imply false source
checking: a stage may be insufficient.

`PositiveNormalizationSubstitutionBounds` bounds the encoded returned
certificate by the encoded input certificate size times encoded replacement
certificate size. The neutral atomic and normal atomic outcomes have their
respective existing encodings. The result assumes a successful raw execution,
not checking or typing. It does not bound transformed terms, execution/history
codes, runtime or native admission resources.

## Native joint histories

The joint lifting component retains the certificate literally and preserves
its Boolean answer. Source/target checking and original lifting are proved
consumers of the same structured history. The beta clause carries independent
raw operation proofs of the substitution/lift square. No target checking or
Holds field is supplied. This is not a generic transport from arbitrary
separate Church-encoded lift and checking witnesses; standard realization
must construct compatible histories for actual original operations.

The substitution component has four families for normal, neutral-atomic,
selected-atomic and weak-head successful returns. Its current replacement is
already lifted to the binder cutoff, following the existing source-substitution
interface. Binders use joint lifting with unchanged replacement certificate
and Boolean answer. The beta square consists of independent raw substitution
operations. Literal source, target, certificate and weak-head target fields
remain explicit. There is no whole output-checking or output-validity input.
Source checking is reconstructed as true from the matched execution clauses.
Failures remain in the complete raw execution relation, rather than being
misrepresented as false semantic conclusions.

The checked construction uses a U4 substitution-history motive. An initial flat
package of two Can2 guards and a low truth map required U5, but sharing the
Boolean algebra before packaging removes that extra rank. Concretely, for
`Map(c,e) = Holds(c) -> Holds(e)`, the package is

```
forall Q : Bool -> U2, Q true -> Q false ->
forall R : U2, (Q c -> Q e -> Map(c,e) -> R) -> R.
```

The open endpoint values and map all have rank 2, so this package has exact
rank 4. Its guard projections open the Boolean algebra; the map projection
uses an explicitly inhabited constant rank-2 family. Introduction, both guard
projections, map projection and conjunction pass original-PTS
checking. No output guard becomes a history field. Checking and raw-operation
consumers now use direct U4 motives, with the obsolete Unit4 padding removed.
The revised native core and every consumer pass fresh acceptance, with fibre
U18 and full consumer type U19.
Lifting history fields dominate these ranks.

Large imported families are reused through typed template parameters and
original substitution. `NamedDependentInstantiation` specializes both the
program and its dependent type. The actual already-proved closed lifting
family fills the parameter; no new operation law or axiom is introduced.
Operation consumers similarly apply a checked template to the actual joint
lifting family and its proved original-Lift consumer. The second parameter
depends on the first; an original dependent application spine fills both.

## Verification and remaining work

All 401 explicit public reports are closed (641 total), with 91 exact source
versions and 92 objects. Fresh compilation, complete recursive VM checking and
exact fresh-pristine comparison pass; all actual results were retrieved.
[Commands and retained focused attempts](COMMANDS.md) distinguish development
feedback from this fresh acceptance. All 2346 prior proofs are preserved.

After this accepted component, native construction/admission of histories
from the original six-rule source, adequate resource bounds, all-stage coverage
and the exact consistency predicate/domain bridge remain separate work. A
standard external construction of a native witness is not a uniform internal
history producer. Goal 4 remains complete; goal 5 remains open.
