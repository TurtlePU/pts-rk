# Verification — full explicit-equality source milestone

All four acceptance stages pass. This verifies the 11 new source modules and
their dependency closure; it does **not** close roadmap stage 1 or constitute
full repository CI. [Final machine-readable record](acceptance/final.json).

| Stage | Exit | Seconds |
| --- | ---: | ---: |
| Fresh source-only build and assumption reports | 0 | 11.536869 |
| Complete recursive VM kernel check | 0 | 11.736374 |
| Fresh pristine upstream build | 0 | 2.860752 |
| Pristine recursive VM kernel check | 0 | 6.189132 |

The audit covers 232 explicit declarations, 277 total closed assumption reports,
33 canonical sources and 34 objects. Every final-stage tool completion was
retrieved and matches its persisted process result. The complete kernel context
summary equals freshly built upstream
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: inherited functional extensionality,
with no unsafe guard, positivity or universe entries. All 2,444 prior proof
files are byte-preserved; the 11 additions give 2,455. The original kernel,
ZFC reference model, note/PDF, root toolchain and driver remain unchanged.
Git HEAD, index and staged bytes are preserved. Nothing was staged, committed
or pushed. No gate checker remains active.

The pinned versions are Rocq 9.2, OCaml 4.14.2, Dune 3.23.1 and Equations
1.3.2+9.2. [Version commands and outputs](support/versions.json).

The final commands, run from `/Users/akuklev/air/pts-rk`, were:

```sh
python3 _build/consistency-stage1-20261113/prepare-acceptance.py
python3 _build/consistency-stage1-20261113/run-acceptance.py fresh
python3 _build/consistency-stage1-20261113/run-acceptance.py kernel
python3 _build/consistency-stage1-20261113/run-acceptance.py pristine-build
python3 _build/consistency-stage1-20261113/run-acceptance.py pristine-kernel
python3 _build/consistency-stage1-20261113/finalize.py
```

The unchanged `tools/check-rocq-dev.sh` builds the generated
`theories/stage1_audit/Stage1Audit.vo` in the fresh absolute directory
`_build/consistency-stage1-20261113/acceptance/fresh-build`. That build starts
with no objects. The separate source-only workspace avoids the pre-existing
duplicate archived Dune packages without changing CI. Recursive checking uses
`rocq check -o -bytecode-compiler yes`, with no omitted dependencies.
[Exact fresh command](acceptance/fresh.command.json),
[kernel command](acceptance/kernel.command.json),
[pristine build](acceptance/pristine-build.command.json),
[pristine kernel](acceptance/pristine-kernel.command.json),
[declaration coverage](acceptance/declarations.json).

Incremental feedback reuses hash-checked accepted dependency objects through
the unchanged development driver. There were 37 recorded attempts: 12 passed
(including one unchanged dependency), 24 had compiler errors, and one stopped
during dependency setup before launching the compiler. The first real error
was fixed before the next attempt; there were no timeouts. All 37 tool receipts
are retained. The setup failure was a missing warm-cache entry for unchanged
`FiniteCodeFragments`; it was compiled and the checker retry passed after its
ordinary proof errors were fixed. [All attempts](feedback-index.json),
[runner](support/feedback.py), [selected exact-source results](acceptance/selected-feedback.json).
Cached feedback is not represented as fresh assumption evidence.

One source snapshot is retained per version in `source-versions`; scripts are
deduplicated by hash in `support/script-versions`. Source/object hashes,
per-stage timestamps, exits and receipts are retained in `acceptance`.
The source checker and compiler are externally verified finite programs.
The exact arithmetic trace, compiler-size comparison and native interpretation
bridge remain obligations in [NEXT.md](NEXT.md).
