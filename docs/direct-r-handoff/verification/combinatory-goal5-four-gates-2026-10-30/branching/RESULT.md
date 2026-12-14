# Gate 1 — actual branching carrier and validity laws

Three new modules are incrementally checked in an isolated source snapshot.
`check09` passes in 11 seconds, with 11 closed assumption reports for Validity
and Operations; the unchanged core has six closed reports from `check07`.
There are 127 public declarations and 31 project dependencies, with exact
compiled/live source matches. This is feedback, not the later joint fresh
acceptance. Original rules, the old U2 carrier and prior pilots are unchanged.

## Exact interface

`BranchingCarrier` uses the same external `StructuralCodes.code` (29 tags and
binary pairs), with a NEW native Church representation whose fold parameter
is `X:U1`. Its carrier is originally typed at U3. Atom, pair, quotation and
independent Gen4 constructors are actual original-PTS terms. The Gen4 fibre
is U6 and its constructor type binds evidence at U7; no Gen5 or cumulativity
was needed. `all_raw_generated` includes every raw tree, accepted or rejected.

The checker directly folds into the EXISTING `GuardedTables.boolean:U1`, using
the EXISTING `InternalComparisonFolds.conjunction`. An NZero leaf returns true,
other leaves false, and a pair returns the AND of BOTH children. The exact
`checker_quote_beta` theorem relates the native program to `accepted` on every
quoted tree. `accepted_pair` is an iff requiring both premises; in particular,
the good/bad pair rejected by this checker was accepted by the old identity
observer. There is no implicit adapter between old and new native carriers.

`BranchingCarrierValidity` constructs Can2 of the checker output FROM Gen4,
using the explicit Unit3 padding and a low motive. It supplies actual guarded
Boolean AND introduction and both eliminations, then specializes these to
`Valid(d) = checker(d) U1 Top Bottom`. All three raw validity terms have full
types at U7. Their arbitrary carrier inputs require the independent Gen4
witnesses; arbitrary naked Church booleans are not assumed canonical. Can2
supports the rank-two implication motives. False cases return the actual
Bottom input when needed or a concrete Top witness; no unrestricted ex-falso
into an arbitrary rank-one type is assumed.

`BranchingCarrierOperations` gives bidirectional guarded truth reassociation
(full type U4), truth unit maps (U2), and raw-node validity reassociation (U7).
These are implications in both directions, not equality of proof histories.
The re-entry term actually constructs `Gen4(Node x y)` and feeds it to the
same two-premise validity program as a new child guard. The data children are
explicit: no general code destructor or recursive comparison is supplied.

## Scope for later resource gates

This completes the requested branching/generation interface test. The generic
all-leaves checker is NOT the full non-idempotent resource-certificate checker.
Actual resource-type/list recognition, child inference, multiset operations,
comparison and source-indexed execution/provenance must still be tied to their
concrete programs. Native equality of the two resource inference results cannot
be substituted for an internal same-ValidResource transport term. Likewise,
passing arbitrary Boolean operands does not prove they are the results of the
intended child inferences. Those integration obligations remain separate.

## Evidence and feedback

- 01/02: immediate missing-target failures while new Dune entries were pending.
- 03: cold dependency build, then a missing space between two proof commands.
- 04: immediate missing Operations target before its Dune registration.
- 05: missing explicit intermediate in a beta-congruence proof.
- 06: isolated snapshot lacked a newly registered peer source; the runner now
  copies newly created peer files and filters only not-yet-created module names.
- 07: core accepted; an unannotated Boolean parameter in an elimination helper.
- 08: another unannotated Boolean parameter in its raw specialization.
- 09: complete target accepted, 11 seconds.

Every stage's command, timestamps, output, exit and owned source hashes are
retained. Proof source versions are deduplicated under content hashes. The
runner's missing-module filtering affects snapshot packaging only; no proof
statement, rule or check is omitted. Exact early Dune snapshots before stage07
were not retained; their failure commands and output were retained. The final
compiler-generated dependency graph and source/bytecode hashes are recorded
in `manifest.json`. All observed warnings are inherited logical-loadpath and
cold-dependency notation warnings, not new proof warnings.
