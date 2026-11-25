# Next decisive resource-beta gate

The identity pilot does not justify treating resource splitting as solved.
Its checked `not_two_premise_checker` is a concrete warning: the current
validity test ignores the entire right field. Reinterpreting that field as a
second argument derivation would be unsound. A new FULL resource-certificate
checker must be fixed before proving both directions with that same predicate;
renaming the identity checker is insufficient.

Use the first duplicating root redex `(lambda x. k x x) u`. Its resource proof
requires two distinct argument derivations of the SAME raw u, potentially at
different resource types, and a function proof whose two domains match them.
The input certificate must retain both witnesses; replacing them by one
idempotent membership fact loses exactly the intended resource accounting.
Forward substitution consumes each supplied witness once and joins the actual
contexts/multisets. Inverse substitution must reconstruct the two disjoint
subderivations using occurrence origins, including binder depth; equality of
raw subjects alone does not determine those origins.

The companion erasing case `(lambda x.k) u` has an empty argument multiset.
The raw u still occurs in source-step/generation evidence, even when it is
ill-typed, rejected, or divergent; no resource typing of u may be demanded.
An independent source-indexed substitution trace can carry all occurrences,
lexical depths and raw endpoints without mentioning validity of an output.
Capacity must bound that whole trace and generated certificates, admit failed
or rejected packets, and must not encode successful acceptance.

The first internal gate is a BRANCHING checker, not another identity lemma:
construct the actual code/Boolean operations validating two resource premises
and multiset/context combination on arbitrary independently generated inputs.
With the present C:U2 encoding, a direct raw fold cannot simply instantiate its
U0 result parameter with Bool:U1. The old comparison machinery uses independent
joint traversals and operation graphs precisely to avoid that illicit step.
A proposed checker must give an actual ranked implementation, exact source
correspondence, and its own derived Boolean output guard. This is a concrete
rank/implementation obligation, not a theorem of impossibility for all checkers.

A useful FIRST branching test is a separate fixed one-level carrier shift:
replace the raw fold's result parameter `X:U0` by `X:U1`. The corresponding
29-tag/pair carrier has the predicted sort U3, and Bool:U1 is then a legitimate
fold result with the concrete AND method. Check these actual terms, canonical
quotation agreement, Boolean-generation closure and the validity transports.
This is smaller than rebuilding joint traversals merely to overcome the local
Boolean-result mismatch. Keep the accepted C:U2 pilot unchanged: the shifted
carrier is a new representation, not implicit cumulativity or a retyping of
arbitrary old inhabitants. Any adapter used later needs its own typing and
computation proof. These new rank/program claims remain a proposed test here.

The candidate generation level need not rise with that one-level data shift.
A first-order telescope of C1:U3 fields followed by U1 validity atoms has rank
four. Gen with exact motive U4 still predicts a rank-six fibre: its binary
constructor handler has rank `max(3+1,4+1)=5`, and binding that handler raises
it to six. Binding the resulting Gen evidence gives a rank-seven transport
type. Thus try the SAME Gen4 level first; do not reflexively introduce Gen5
or padding to U5. These are formation calculations to verify with the actual
new terms, not claims covered by the accepted C:U2 pilot.

The shift does not supply general code-valued destructors or comparison.
A direct fold returning its OWN shifted carrier of sort U3 still cannot use
that type at its U1 result parameter; a code-to-Boolean comparison accumulator
is higher again. Uniformly raising both carrier and fold level preserves this
self-fold gap. This observation concerns that particular implementation, not
an impossibility of destructors or a proof of unavoidable repeated rank
escalation. Fixed higher-rank drivers with lower-rank output data, explicit
re-encoding, or the existing independent joint operation graphs may avoid it.
Use those when the concrete occurrence/provenance operations require them;
then check that the same data/validity interface and generated evidence can
actually re-enter. The direct Boolean fold alone does not decide that issue.

After fixing that checker, prove actual original-PTS terms of both implications
between its input/output validity atoms under independent generation,
capacity and raw-substitution provenance. Do not supply output formation,
output typing, output acceptance, a general preservation theorem, or a
property-specific generation premise. Then repeat the transformed-driver
re-entry test with actual generation production. The identity pilot shows such
production is possible for one homomorphic transformation; it does not prove
that the duplication/provenance transformation admits the same low motive.
