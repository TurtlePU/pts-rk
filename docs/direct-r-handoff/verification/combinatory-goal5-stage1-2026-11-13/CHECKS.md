# Fresh stage-1 verification

Both obligations pass. The exact construction and its limits are in
[CONSTRUCTION.md](CONSTRUCTION.md); the machine-readable result is
[acceptance-summary.json](acceptance-summary.json).

| Gate | Fresh build | Recursive kernel | Pristine build | Pristine kernel |
| --- | ---: | ---: | ---: | ---: |
| Compiler and resources | 3235.247683 s | 2268.789401 s | 2.772986 s | 6.103381 s |
| Arithmetic checker | 43.889096 s | 12.257588 s | 2.679696 s | 6.003058 s |

All eight stages exited 0 and their actual attached-session completions were
retrieved. Each fresh build used a new absolute Dune build directory, a
source-only dependency closure and the unchanged `tools/check-rocq-dev.sh`.
The complete recursive check used `rocq check -o -bytecode-compiler yes`.
The exact commands, environments, launch/completion times, stdout and receipts
are retained in [compiler acceptance](acceptance/) and
[arithmetic acceptance](arithmetic-acceptance/).

* The compiler gate covers 38 new modules, 536 explicitly audited declarations,
  1,111 closed reports, and 196 canonical sources / 197 objects.
* The arithmetic gate covers 31 new modules, 392 explicitly audited declarations,
  496 closed reports, and 65 canonical sources / 66 objects.
* Their canonical source union contains 227 files. Counts of reports include
  dependency reports and are not counts of distinct theorems across both gates.

The recursive context summaries match fresh pristine revision
`723cf2ec61c737ae82ba33d2e7db44f650122b0e` exactly: inherited dependent functional
extensionality only, predicative Set, no unsafe fixpoints, no assumed positivity,
and no type-in-type. Every new explicitly printed declaration is closed under
the global context. No new Rocq axiom, admission or unsafe option is introduced.

[Versions](support/versions.json): Rocq 9.2, OCaml 4.14.2, Dune 3.23.1 and
rocq-equations 1.3.2+9.2, in the pinned `pts-rk-ci` environment. The driver and
source-only snapshot configurations are retained. This is dependency-closure
acceptance, not a claim that whole-repository CI was run.

## Preserved work and feedback

Of 2,456 prior proof files, 2,455 remain byte-for-byte unchanged. The sole
authorized edit is the direct-constructor reconstruction in
`ExplicitProofReconstruction.v`; its original and current hashes are recorded.
All 69 additions are registered exactly once in Dune. Git HEAD, index and staged
diff are unchanged. Nothing was committed or pushed. The Agda/MM0 sources and
the reference ZFC development are preserved.

The [feedback index](feedback-index.json) retains 344 attempts: 96 successful
checks, 241 exit-1 failures, five 60-second timeouts, one deliberate interruption
(exit 130), and one pre-compiler cache setup failure. Four exit-1 runs include
a Rocq SEGV while overly broad tactics attempted numerical conversion;
explicit conjunction/list construction passes in the corrected versions.
These failures are retained rather than presented as successful checks.

The attached receipt for `mass-encoding-01` was lost across a server restart.
Its runner result records timeout 124 at 04:31:25 UTC; the earlier recovery note
and later reconciliation preserve that distinction. No receipt or success is
fabricated. Every selected passing feedback result and every fresh acceptance
stage has a retrieved completion. A warm-cache inconsistency after changing the
EA calculus was fixed by rebuilding its dependents; fresh acceptance uses no
such cache. No scheduling delay is attributed to the compiler.

[Source versions](source-versions/) and [script versions](support/script-versions/)
are stored once per hash. Per-attempt commands, exits, logs and source mappings
are retained, including old absolute paths. The [source map](source-map.json)
records the exact compiled closure. No generated proof objects or build caches
are included in this archive.

## Presentation

The note now states the exact arithmetic trace, compiler bounds and three
remaining stages, and condenses the supported native alternative.
The [document audit](note/audit.json) records the rebuilt PDF, extracted content,
proof badges, local-link checks and visual review. Document checks are separate
from the two formal acceptance gates.
