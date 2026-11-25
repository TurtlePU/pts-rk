# Read-only lifting audit review

This review covers the exact script/source hashes in [REVIEW.json](REVIEW.json).
The runner remains a draft; this is not fresh acceptance. No proof, Dune, runner
or shared handoff was edited, and no compilation or acceptance stage was run.
Python AST parsing and `bash -n AUDIT.sh` passed. The earlier arrow archive was
moved to this shared `worker-arrow` directory without duplicating its sources.

## Acceptance runner

The reviewed runner retains the required checks:

- A new absolute snapshot and build directory, no copied compiled interfaces,
  exact frozen inputs and all requested modules built.
- Full recursive `rocq check -o -bytecode-compiler yes`; no skipped dependencies
  or weakened kernel mode. Main build/replay budgets are each 7200 seconds.
- A separately reconstructed pristine `723cf2ec61c737ae82ba33d2e7db44f650122b0e`
  source tree, fresh build and recursive replay, followed by exact complete
  `CONTEXT SUMMARY` comparison.
- Individually bracketed `Check`/`Print Assumptions` reports for every inventoried
  declaration, demanding one closed report each; compiled/frozen/live source
  equality; all 1730 turn-baseline proofs and all prior duplication inputs
  unchanged; HEAD, index, staged diff and tracked proof diff preserved.
- All four stage exits and recorded retrievals required before acceptance;
  no unfrozen new Rocq source permitted at final audit.

The formerly reported archive self-reference and stale duplication STATUS text
are **already corrected** in the reviewed `archive.py`. Its previous canonical
source archive is now the accepted duplication archive, and its STATUS names
lifting/comparison wrappers and retains the native-inversion boundary.

Pre-launch actions remain: finalize `modules.json`, run and retain
`registration-audit.py`, then freeze. That registration/safety scan is a separate
script, not automatically called by `AUDIT.sh`. The current 17-module preview
has 461 explicit declarations, including three constructors. No unsupported
Record/Structure/Program/Equations declaration or multiple declarations on one
line was found in those inputs (the two Equations hits are imports). The lexical
scanner is not a general Rocq parser; recheck its coverage if later modules add
such forms. `prepare.py` independently rejects a module list that differs from
all new `.v` files, so the pending new generation-core split cannot silently be
omitted. No missing mandatory kernel/pristine/preservation gate was found.

## Mathematical boundary

`ResourceSourceLift` is an independent constructor graph, not a predicate with
its desired endpoint generation as a field. Its binder rules recursively lift
both the original annotation/domain at cutoff k and the body at successor k;
variables use the independent index-lifting graph. Its opened-output-algebra
consumers construct generation of both source endpoints. Sort leaves do not
require a natural cutoff, so the general native graph should not be advertised
as proving every arbitrary cutoff natural or every source scoped.

`ResourceSourceLiftRealization.standard_typed` and `raw_coverage` separately
connect the actual original annotated `Context.wr` operation to the quoted
native graph, for arbitrary scoped source codes and the exact successful raw
renaming output. `shifted_code_exact` is the explicit operation agreement. This
is constructive external standard realization, not native extraction or a
native all-Gen-to-Lift producer.

`ResourceAnalysisLift.lift_args_from` stores no source/target Analysis or Valid
field. Its recursive fields are the independent lifting relation itself.
Lambda uses an actual annotation-lift certificate and both Bound/Outer operation
certificates; application/cons use the actual ordered Append certificates.
The argument-list nil case needs source lifting, but no resource analysis of
the erased argument. Source proof, resource type and residual remain literal
shared indices. `ResourceAnalysisLiftEndpoints` constructs both endpoint
Analysis/Arguments graphs from these data with actual closed helper inhabitants;
the generic parameters are installed, not left as public semantic assumptions.
No target-as-premise or proof-generation cycle was found in these interfaces.

This does **not** yet establish arbitrary native graph inversion, native
production of a lifting driver from arbitrary Gen/Scope/Analysis evidence,
resource adequacy for original PTS typing, or uniform internal consistency.
A standard AnalysisLift realization must independently construct all its local
operation witnesses and retain exact source/target context codes. The constructor
interface alone is not that theorem. Scope remains a separate coindexed issue.
The existing external `ResourceAnalysisShift` covers ordered contexts and
multiplicity, including rejection results; it must not be relabelled as the
native driver-production theorem.

## Generation rank and measured proof boundary

The inspected generation design is rank-correct in form: an opened output
predicate P:C1→U4 is used inside `Unit11→P(endpoint)`, where
`Unit11 = ΠX:U10. X→X` is actually sorted at U11 and has its displayed inhabitant.
The resulting motive has exact U12, matching AnalysisLift's motive universe;
the complete consumer type is U15. No cumulativity or whole high-rank Gen4
witness is inserted into its own recursive motive. Recursive generation uses
actual child hypotheses; annotation/nil generation comes from SourceLift.

Root check14 is **not accepted**, but its log localizes the issue precisely:
all four generic type cases took 15.857s plus 15.510s Qed replay; all four
consumer bodies passed in 63.873s plus 61.820s Qed replay. The first error was
only `parameter_type_filling` line124, `change ...`: Not convertible. Thus
no rank or handler-typing error appeared before installation. A finite split
on the unresolved Boolean parameters before named substitutions is the first
small repair to inspect. Splitting the accepted generic core can reduce later
iteration cost; it does not require a different mathematical motive. Do not
count check14's accepted prefixes as a completed theorem. Later root revisions
and checks are outside this exact source review unless separately recorded.
