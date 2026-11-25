# Re-entry revision: verification setup

Historical preparation record. Fresh acceptance subsequently passed; see
[final results and commands](COMMANDS.md). The preparation statuses below
retain what was known at capture.

Setup is ready; fresh acceptance remains pending.
The current mathematical boundary is the accepted
[same-classifier re-entry obstruction](../combinatory-goal5-step1-boundary-2026-11-07/BLOCKER.md).
The next invariant must connect the chosen certificate to its construction,
or support lower-rank observations at the actual classifier, with original
typing and Bottom separation checked together.

Three additive candidates are selected:

| Candidate | Planned contract |
| --- | --- |
| `LowValidityObservations.v` | Actual native low-Bottom-to-Holds observations using the existing Holds predicate. |
| `WeakHeadBottomSeparation.v` | Original-typing separation at weak-head normal forms, without invoking normalization. |
| `ResourceAnalysisObservations.v` | Reuse the exact native Analysis rules and operation guards at motive 0; map Analysis4 to observational Analysis0 through Unit3 padding, and construct observational Analysis0 from Bottom0 at arbitrary indices. |

The third candidate uses `ResourceAnalysisNative`, `LowValidityRankPilot` and
`NamedInstantiation`; its actual dependency closure will be discovered from the
source. It does not require the earlier 90-source realization/boundary closure
solely to combine claims. Standard realization and re-entry are not claimed.
All three final contracts and import closures must be reviewed before freezing
a fresh audit.

The [new baseline](setup/baseline/baseline.json) preserves 2323 prior proof
files, 103 original core/ZFC files and 14 configuration files. At capture there
was no proof delta from the accepted boundary. HEAD is
`0b1bba84aad6d1bb63383223a3fd94121342c626`; raw index and staged-diff hashes are
unchanged. The existing dirty worktree is preserved. Capture stores hashes,
one scoped textual proof/configuration diff and exact scoped Git commands;
it does not copy prior proof archives or PDF bodies.

Pinned versions are Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2
and Stdlib 9.1.0. The [setup record](setup/setup.json),
[artifact manifest](setup/manifest.json) and
[helper changes](setup/helper-template.diff) retain provenance.

| Accepted cache | Exact current source/object pairs |
| --- | ---: |
| Step 1 boundary | 90 |
| Joint native Walk | 83 |
| Annotated source substitution | 69 |
| Lift chain | 113 |
| Unselected-variable clause | 62 |

The union contains **140 pairs**, each matching live source bytes and the
object hash recorded by its accepted audit. The
[cache catalog](setup/baseline/cache-inventory.json) and
[origins](setup/baseline/cache-origins.json) give exact paths and hashes.
`ResourceSubstitutionComputedHead` is not in this automatic pool: its older
cache has no matching recorded object inventory in the selected audit. If the
new candidate needs it, first check the missing dependency closure separately;
do not silently treat its old cached object as newly audited evidence.

The scratch root is `_build/resource-reentry-revision-20261107`. Once a candidate
has been chosen, run from the repository root, using a new label for every
attempt:

```sh
python3 _build/resource-reentry-revision-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

For the third candidate, the assigned worker is `observations-graph`:

```sh
python3 _build/resource-reentry-revision-20261107/feedback/check.py observations-graph LABEL ResourceAnalysisObservations --seconds 60
```

Add `--prepare-only` to discover imports and prepare source inputs without a
proof compiler. An explicitly supplied successful peer can be reused with
`--cache _build/resource-reentry-revision-20261107/PEER/build/default`.
Peer objects must match a successful focused result and the current source.
The helper uses the unchanged `tools/check-rocq-dev.sh`, original namespaces,
one worker workspace, exact dependency pairs and Rocq `-time`. It pins the
actual closure, original core/ZFC, configurations and baseline Git state;
outside proof changes are observed separately. Attempts and source versions
are retained. Actual tool retrievals must be recorded separately from the
helper's postcheck completion timestamp.

The [readiness check](setup/readiness/receipt.json) exited 0 with
`--prepare-only` on `LowValidityBoundary`: 19 sources, no compiler launch and
no build directory. Every prior proof and configuration hash still matches.
This is infrastructure preparation, not a new proof check.

After stable focused passes and review, fresh acceptance must still include a
source-only absolute build, exhaustive public reports, the complete recursive
VM kernel check, fresh pristine comparison, exact source/object preservation
and actual Dune registration. No such stage has been launched here. Existing
proofs, Dune files, research notes and root handoff documents were not edited.
