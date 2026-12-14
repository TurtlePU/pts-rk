# Normal-model comprehension — 24 October 2026

Final source: `theories/CombinatoryLogic-rk/agda/NormalizedModelComprehension.agda`,
225 lines, SHA256
`02c0acb8227b6c5c89e6f37663f65aa1721a7e2521bf29457b9bc4eb0e4e3e5d`.
No pre-existing proof source was changed by this worker.

Final fresh check 12 PASS **06:40:08–06:43:41 UTC**, exit 0, zero warnings.
Pinned Agda 2.8.0-3d04bac, Cubical v0.9 commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.
Every invocation uses `--safe --no-default-libraries`, copied sources,
isolated `AGDA_DIR`/`XDG_DATA_HOME`, and a 3 GiB heap cap. Final 12 additionally
uses `--ignore-interfaces` and copies no interfaces. Incremental checks copy
dependency interfaces from the previous fresh 83-module aggregate at
`/tmp/pts-rk-combinatory-agda.UFoWrt/source`; no safety option is weakened.

Live scratch: `/tmp/pts-rk-model-comprehension.gMDJwt`. Actual invocations:

```sh
bash /tmp/pts-rk-model-comprehension.gMDJwt/check.sh NN
bash /tmp/pts-rk-model-comprehension.gMDJwt/probe-check.sh NN PROBE
bash /tmp/pts-rk-model-comprehension.gMDJwt/check.sh 12 fresh
bash /tmp/pts-rk-model-comprehension.gMDJwt/archive.sh
```

Each attempt retains its exact expanded command/environment, copied-source
manifest, immutable module snapshot, complete compiler log, numeric exit
and start/end times. The two drivers were never edited while running.
Concurrent probes had independent source/configuration/data directories.

| Attempt | UTC start–end | Exit | Scope/result |
| --- | --- | --- | --- |
|01|06:31:17–06:31:19|42|Imported `single` name clashed with the new singleton operation; hidden explicitly.|
|02|06:32:14–06:34:24|143|Full initial draft stopped during expensive elaboration.|
|03|06:34:24–06:36:15|143|Explicit normal-equality endpoints; same later slowdown.|
|04 core|06:34:40–06:34:42|0|Primitive operations and comprehension beta/eta; zero warnings.|
|05 projection|06:35:13–06:36:15|143|Longer projection/lifting prefix stopped.|
|06 lift|06:35:14–06:36:15|143|Prefix including the derived lift comparison stopped.|
|07 fstid|06:36:15–06:36:18|0|Through pairing uniqueness and projection of identity; zero warnings.|
|08 projcomp|06:36:16–06:37:21|143|Adding only the projection-composition wrapper isolated the slowdown.|
|09 directprojection|06:37:21–06:38:44|143|Direct normal-image proof of the same wrapper remained expensive.|
|10|06:38:45–06:38:49|0|Complete module after omitting redundant wrappers; zero warnings.|
|11|06:39:48–06:39:52|0|Final source, adding guard independence and arbitrary-output-guard naturality; zero warnings.|
|12 fresh|06:40:08–06:43:41|0|Final complete fresh safe import closure; zero warnings.|

Exit 143 records an intentional SIGTERM for diagnostic isolation, not a
compiler rejection or successful check. All six interrupted runs retain
their numeric status and frozen source. Unused generated `q`/`single`
prefix files are retained in `probes/` but were not checked independently.
No timeout, driver failure or hidden failed compiler attempt occurred.

## Checked interface and boundary

The 27 public declarations assemble QIIRT-direction terminal substitution,
projection, first/last components, computed rank-and-type `sndType`, guarded
pairing and its `TmAt` version, variable/singleton/lift operations and the
derived lift guard. Proofs establish pairing beta/eta/uniqueness, guard
independence, first/last/pairing substitution naturality, and pairing
naturality for every admissible output guard. Literal lifted images and
variable/singleton code regressions compute by `refl`. Context eta is not
function eta; original typing remains unchanged.

The redundant projection-composition/projection-lift adapter aliases and
the draft lift-as-pair comparison were omitted after prefix isolation.
The existing component projection-composition and projection-lift theorems
remain unchanged and checked; this does not assert that the draft new
comparison was verified. No original operation was made abstract and no
postulate, target-theorem premise or disabled checking was introduced.
This is a semantic normal-model interface, not a literal QIIRT recursor,
binder-free evaluator, Church compiler or strict equality theorem for all
proof-bearing records. Root aggregate/PDF verification is separate.

`archive.sh` preserves every payload byte-for-byte, verifies the final source
against attempt 12, checks compiler warnings and source whitespace, and
refreshes `archive.sha256`. No compiled caches or full copied source trees
are archived. This evidence was finalized after an interrupted agent turn;
the already completed compiler result is read from its original timestamps
and exit file, not reconstructed from a later aggregate.
