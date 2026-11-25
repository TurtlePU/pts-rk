# P application classifier recovery: checked scope and exact-law boundary

Frozen new source: `theories/CombinatoryLogic-rk/agda/NormalizedModelProduct.agda`,
91 lines, SHA256
`a948644247af8ef6b044cdfdb88b4eb8b4f3249e08d55c801236d47b58ece083`.
Only this module and this evidence directory were changed by this task.
Earlier proof sources, aggregate imports, note and shared handoff documents
were not edited by this worker.

## Accepted scope

- `wk` is literally `fstS id`, not a substituted projection alias;
  `weaken-code` proves normal semantic term substitution along it has exactly
  the native shifted code, for any normal context and domain.
- `ElApp` translates a semantic application's ranked result guard into the
  common model's computed-type decoding guard.
- `Instance.head` is the literal empty-substitution image of the closed P
  atom; `head-code` proves agreement with its exact original annotated term.
- For arbitrary ranks, context, domain code `X` and valid universe guard,
  `first-guard` derives the actual first P application's classifier from its
  original typing and beta soundness. It permits any valid first application
  certificate; no result guard is a premise.
- `family-guard` derives the second argument's exact dependent family type
  from **any** valid second application certificate. It uses the proved native
  semantic product injectivity, including the hidden ranks; it does not assume
  injectivity or certificate uniqueness for the literal source QIIRT.

The complete exact opened-family `ElApp` adapter and guarded `beta-P` equation
are **not accepted** in this module. The full candidate's prefix through
family recovery and module specialization passed. Prefixes including the
opened-application typing proof were stopped for elaboration cost. Adding an
explicit native typing helper and then moving opening laws to an independent
domain/family module did not produce an accepted full result within the scoped
attempt. The two verbosity probes did not yield a finer declaration-level
diagnosis; neither stopping nor slow elaboration is a proof rejection or a
mathematical impossibility theorem. All unaccepted definitions were removed
from the live source before the final check and retained in immutable attempt
snapshots. Existing `NormalizedModelBeta.Product` remains unchanged.

Next obligation: efficiently typecheck the exact opened family using `fstS id`
and `sndS id`, identify it with the old normalized native family, and assemble
the arbitrary-guard P equation. A truly abstract native opening adapter or a
separately opaque generic proof may avoid the observed specialization cost.
No new source elimination, adequacy, normalization algorithm or internal
consistency result is claimed here.

## Checking and attempts

Each immutable driver copies all sources into a separate attempt directory,
isolates `AGDA_DIR`/`XDG_DATA_HOME`, records hashes, exact expanded compiler
command, UTC start/end/status and complete log, and uses the pinned Agda
2.8.0-3d04bac/Cubical v0.9 checkout
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Compiler flags are
`--safe --no-default-libraries`, plus `--ignore-interfaces` for fresh acceptance
and `+RTS -M3G -RTS`. Incremental dependency interfaces come from the preceding
94-module fresh aggregate `/tmp/pts-rk-combinatory-agda.jlPWHp/source`.
No running copied source or driver was edited.

Driver invocations use the directory of this file and scratch
`/tmp/pts-rk-model-product.dDoTHt`:

| Attempt | Driver arguments | Result |
| --- | --- | --- |
| 01 | `CHECK.sh 01 incremental` | Exit 0, 11:41:37–39 UTC: first-result/family recovery prefix. |
| 02 | `CHECK.sh 02 incremental` | Exit 143, 11:42:48–11:45:36: full candidate stopped for elaboration. |
| 03 | `VERBOSE.sh 03 incremental` | Exit 143, 11:44:43–11:45:36: `tc.decl:10` diagnostic stopped. |
| 04 | `CHECK.sh 04 incremental` | Exit 143, 11:45:37–11:48:08: opaque guard proofs, full candidate stopped. |
| 05 | `PROBE.sh 05 incremental /tmp/pts-rk-model-product.dDoTHt/prefix-module.agda` | Exit 0, 11:46:52–55: prefix through dependent module specialization. |
| 06 | `PROBE.sh 06 incremental /tmp/pts-rk-model-product.dDoTHt/prefix-opened.agda` | Exit 143, 11:47:14–11:49:38: opened-type prefix stopped. |
| 07 | `PROBE.sh 07 incremental /tmp/pts-rk-model-product.dDoTHt/prefix-typing.agda` | Exit 143, 11:48:08–11:49:38: opened-typing prefix stopped. |
| 08 | `CHECK.sh 08 incremental` | Exit 143, 11:49:38–11:52:23: explicit native opening helper, full candidate stopped. |
| 09 | `CHECK.sh 09 incremental` | Exit 143, 11:51:02–11:53:53: independent-domain Opened module, full candidate stopped. |
| 10 | `TRACE.sh 10 incremental` | Exit 143, 11:52:23–11:53:53: `tc:20` diagnostic stopped. |
| 11 | `CHECK.sh 11 incremental` | Exit 0, 11:53:53–56: final 91-line source, narrower scope explicitly retained. |
| 12 | `CHECK.sh 12 fresh` | Exit 0, 11:54:09–11:57:58 UTC (229 seconds): final frozen source, fresh safe check, zero warnings. |

All exit-143 runs were explicitly stopped with SIGTERM; none counts as an
accepted check or compiler proof rejection. No Agda failure was hidden by the
successful prefix checks. `ARCHIVE.sh` copies all completed attempts and prefix
inputs byte-for-byte, records versions/final source hash, compares the final
snapshot to live source and verifies the complete payload manifest. Interface
caches and copied dependency trees are not archived. No Rocq/MM0/full-CI check
is claimed by this worker; root performs the combined Agda aggregate separately.
