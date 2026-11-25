# Normal natural-model interface — 24 October 2026

Final module: theories/CombinatoryLogic-rk/agda/NormalizedNaturalModel.agda,
242 lines, SHA256
afd25a153032221b55a68b060780c2a25c05a42d5270b4ec5f3bef48c828ddda.
Root authored the adapter; the dependent-atoms worker completed its checking
and explicit context annotations. No pre-existing formal source was changed.

The module aligns the normal algebra's substitution direction with the
QIIRT, computes RankedTy, proves the full rank-and-type fibre isomorphism,
and exports normalized dependent substitution/application. Type and term
substitution identity/composition and computed substitution typing are proved.
Universe rank/type/decoding projections compute in three closed refl tests.
Only the redundant adapter category-associativity wrapper was omitted;
NormalizedSubstitution.associative remains the existing checked component
theorem. Comprehension and other component naturality laws are not all
re-exported. No literal QIIRT interpretation or binder-free evaluator is claimed.

## Commands and evidence

All invocations ran from /Users/akuklev/air/pts-rk, using
/tmp/pts-rk-normal-model.I0cOdE/check.sh. The final driver is archived here;
each attempt has its exact expanded compiler command and immutable module
snapshot. Historical driver changes and the two driver failures below are
explicitly distinguished from compiler results. The pinned versions are
Agda 2.8.0-3d04bac and Cubical v0.9 commit
b150186d2544e7efeddd31e5d14a8b9ecbb100f7.

```sh
bash /tmp/pts-rk-normal-model.I0cOdE/check.sh NN
bash /tmp/pts-rk-normal-model.I0cOdE/check.sh NN incremental
bash /tmp/pts-rk-normal-model.I0cOdE/check.sh NN incremental verbose PROBE
```

Every compiler invocation used --safe --no-default-libraries, a 3 GiB RTS
heap cap, copied project sources and isolated AGDA_DIR/XDG_DATA_HOME. The
default mode adds --ignore-interfaces; incremental mode copies only dependency
interfaces from attempt02. Prefix probes are immutable shortened copies, not
changes to imported libraries or safety settings. No global --cubical flag.
Verbose modes used tc.decl:10 for05 and tc.decl:50 thereafter; this binary
produced no useful declaration trace, so exact prefixes isolated slow checks.

| Attempt | UTC start–end | Status | Scope/result |
| --- | --- | --- | --- |
| 01 fresh | 05:43:32–05:46:50 | 42 | Raw app constructor clashes with adapter app. |
| 02 fresh | 05:47:07–05:50:38 | 42 | Unexpected generalized implicit argument in assoc left-hand side. |
| 03 incremental | not captured | driver1 | Shell nounset error on an empty array, before compiler invocation. |
| 04 incremental | 05:51:31–05:56:31 | 143 | Full draft stopped during expensive elaboration. |
| 05 incremental verbose | 05:56:31–05:58:20 | 143 | Full draft with context adequacy import, stopped. |
| 06 incremental verbose | 05:58:20–05:59:12 | signal15/driver2 | Stopped diagnostic; edited driver then failed to record ordinary completion files. |
| 07 probe-prefix | 05:59:13–05:59:15 | 0 | Carrier and ranked-path prefix. |
| 08 probe-fibre | 05:59:43–05:59:45 | 0 | Entire rank-aware fibre isomorphism. |
| 09 probe-embed-explicit | 06:00:25–06:00:27 | 0 | Explicit embed-type endpoints. |
| 10 probe-actions | 06:00:43–06:02:05 | 143 | Contains slow assoc wrapper. |
| 11 probe-laws | 06:00:44–06:02:05 | 143 | Contains slow assoc wrapper. |
| 12 probe-category | 06:01:05–06:02:05 | 143 | Category prefix including assoc. |
| 13 probe-actions-explicit | 06:01:55–06:03:48 | 143 | Explicit contexts; still contains assoc. |
| 14 probe-comp-explicit | 06:02:38–06:02:41 | 0 | Through composition operation. |
| 15 probe-left-explicit | 06:02:40–06:02:42 | 0 | Through left identity. |
| 16 probe-category-explicit | 06:02:41–06:04:54 | 143 | Adding assoc again isolates the slowdown. |
| 17 probe-identities-explicit | 06:03:47–06:04:00 | 0 | Both identity laws. |
| 18 incremental | 06:04:54–06:06:26 | 143 | Full draft without assoc; remaining implicit endpoints are expensive. |
| 19 probe-noassoc-actions | 06:05:56–06:06:10 | 0 | Computed substitution typing and type identity. |
| 20 probe-noassoc-laws | 06:05:57–06:06:13 | 0 | All type/term substitution laws with explicit endpoints. |
| 21 incremental | 06:06:27–06:07:41 | 143 | Remaining universe/application implicit endpoints are expensive. |
| 22 incremental | 06:07:40–06:07:54 | 42 | Generalized rank arguments must precede the native context argument. |
| 23 incremental | 06:08:12–06:08:26 | 0 | Complete final module; zero warnings. |
| 24 fresh | 06:08:48–06:12:04 | 0 | Final source and full fresh import closure; zero warnings. |

The first two attempts and03 were root runs. Subsequent diagnostic probes
sometimes ran concurrently, always with separate copied source/configuration
directories. A status143 is an intentional SIGTERM, not a mathematical
counterexample, compiler rejection or successful check. Process snapshots
and interruption times are retained. Attempt06's Agda process was explicitly
stopped; modifying the driver while it was pending caused shell exit2 after
termination. Its DRIVER-FAILURE.md preserves the exact tool output. No
compiler exit/status is fabricated for03 or06.

No core operation was made abstract and no unsafe flag, postulate or target
premise was introduced. Explicit source/target context parameters prevent
elaboration from unnecessarily unfolding normalization through the context
aliases. Completed incremental checks do not replace the final fresh check
or root aggregate. Attempt24 independently supplies the fresh safe worker
check; its module snapshot matches the final live source byte-for-byte.
This archive retains logs, commands, timestamps, statuses,
resource snapshots, source snapshots and manifests; it excludes full source
trees and all compiled caches.
