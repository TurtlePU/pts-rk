# Accepted positive execution resource gate

[Final acceptance](acceptance/final.json) verifies all eight additive modules:
190 explicit public declarations are closed (248 closed reports overall), with
34 frozen source files and 35 compiled objects. Every object was recursively
checked with VM checking enabled. The complete transitive assumption inventory
matches the separately rebuilt pristine upstream `723cf2e` exactly: inherited
dependent functional extensionality only, with no new axioms or unsafe flags.
This is the complete dependency gate for these modules, not full repository CI.

The numerical bounds cover the actual all-stage instrumented workers on all scoped term and raw certificate
inputs, including `None`. They bound main calls, declared primitive charges,
stored field volume and output certificate encoding, and hence the serialized
main-call history. They do not bound native auxiliary witnesses, charge
serialization or bit runtime, prove arithmetic-cut closure, or complete native
admission/internal consistency.

| Stage | Seconds | Actual session → completion | Exit |
| --- | ---: | --- | ---: |
| Fresh source-only build | 36.777979 |95012 →8a856c |0 |
| Full recursive VM check |12.876802 |39794 →2dfd3c |0 |
| Fresh pristine build |2.709652 |87446 →aaaaed |0 |
| Fresh pristine VM check |6.155723 |4239 →b4f407 |0 |

Every returned tool object was saved immediately, then the separate retrieval
record was written. See [actual completion confirmations](acceptance/tool-retrieval-confirmations.json)
and the [independent stage review](review/independent-stage-review.json).
Strict finalization (`34e2fd`) and archival (`58dc2e`) both returned 0. All 2358 prior
proof files, pinned configurations/vendor inputs and Git metadata remain exact;
2366 current proof files consist of that baseline plus these eight candidates.
The only Dune change is the reviewed insertion-only module/alias registration
`774970769ada5dc90a1df4c3043dad6b21b27df48916095c7d3e4a53fcf99efe`.

Commands were executed from the repository root using the pinned Rocq 9.2/
OCaml 4.14.2 environment through the retained runner:

```sh
python3 _build/positive-execution-20261108/audit-runner/seal.py --root-final-list-confirmed
python3 _build/positive-execution-20261108/audit-runner/prepare.py
python3 _build/positive-execution-20261108/audit-runner/authorize.py --freeze-confirmed
python3 _build/positive-execution-20261108/audit-runner/run.py fresh
python3 _build/positive-execution-20261108/audit-runner/retrieve.py fresh
python3 _build/positive-execution-20261108/audit-runner/run.py kernel
python3 _build/positive-execution-20261108/audit-runner/run.py pristine-build
python3 _build/positive-execution-20261108/audit-runner/retrieve.py kernel
python3 _build/positive-execution-20261108/audit-runner/retrieve.py pristine-build
python3 _build/positive-execution-20261108/audit-runner/run.py pristine-kernel
python3 _build/positive-execution-20261108/audit-runner/retrieve.py pristine-kernel
python3 _build/positive-execution-20261108/release.py finalize
python3 _build/positive-execution-20261108/release.py archive
```

The full VM stage and pristine build ran independently in parallel after fresh
build completion. Limits were 1200s for fresh/full VM and 600s for each pristine
stage. The source-only snapshot contained 41 files and zero compiled objects;
its manifest is `36a69cd3b9f44ec7f1d4f9f67bc88102da79754f52b24a4713a8cf4f7c0e5fb9`.
The record inventory includes `run`, `Run`, and its three projections. An
imported-object probe independently confirmed that `run_rect`, `run_ind`,
`run_rec` and `run_sind` are absent; all 190 names/kinds/source lines agree with
the independent sentence/token parser.

[Focused feedback](worker-feedback/summary.json) retains 58 attempts and 1844
artifacts, including failures, the SyntaxBounds timeout and unchanged Runtime
warm preparation. Trace02 is a successful persisted-result recovery whose
direct tool handle was lost; Execution05 is a failed persisted-result recovery.
Neither is relabeled as an actual direct completion. Trace03 is an actually
retrieved cached confirmation, not a rerun of `Print Assumptions`; the fresh
source-only audit supplies the new reports. Original result/receipt bytes and
failed archive-preparation versions remain retained. Preparation-only Runtime
metadata has no compiler exit field; its external success is normalized only
against the actual no-compiler tool receipt. No fresh acceptance guard changed.

The [acceptance manifest](acceptance/manifest.json) contains 143 artifacts and
55 canonical source references. Its SHA256 is
`d8a87eabdfffd19dd61d2bf444e6aaf67f5883b75312f19c5387339c7f48f258`;
`final.json` is
`1f643c929a125d97f301a40f3d3a505bae04ebfc4a1c65a92ad67ba025053833`.
No source commit or push was made.
