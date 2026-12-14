# Verification — continuation iteration and streamlined note

[Fresh proof acceptance](acceptance/final.json) passes: **74 explicit public
reports**, 167 total closed reports, **54 compiled canonical sources / 55
objects**, full recursive VM kernel checking and exact fresh-pristine
assumption comparison. All 2,433 prior proof files remain unchanged; three
additions give 2,436. Only inherited dependent functional extensionality
occurs transitively, identical to pristine
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`. No unsafe flags or new axioms.

This is a dependency-closure audit, **not full repository CI**. The canonical
isolated workspace avoids pre-existing duplicate archived Dune package
registrations. The incremental driver and CI are unchanged. The live Dune
delta is exactly three modules and their audit alias. Git HEAD/index/staged
bytes are preserved; no commit or push. No gate checker remains active.

## Exact proof commands and completions

All expanded argv, environment settings, launch/completion timestamps and
actual tool completions are retained. Every completion body matches its
persisted process result. Elapsed seconds are monotonic runner measurements;
retrieval delays are recorded separately and not attributed to compilation.

| Stage | Exit | Seconds | Launched UTC | Process completed UTC | Retrieved by UTC |
| --- | ---: | ---: | --- | --- | --- |
| fresh | 0 | 146.761220 | [2026-11-12T04:50:11.660195+00:00](acceptance/fresh.command.json) | [2026-11-12T04:52:38.423615+00:00](acceptance/fresh.result.json) | [2026-11-12 04:53:22 UTC](acceptance/fresh.tool-completion.json) |
| kernel | 0 | 120.603403 | [2026-11-12T04:53:22.806117+00:00](acceptance/kernel.command.json) | [2026-11-12T04:55:23.411345+00:00](acceptance/kernel.result.json) | [2026-11-12 04:55:50 UTC](acceptance/kernel.tool-completion.json) |
| pristine-build | 0 | 2.951555 | [2026-11-12T04:55:50.933135+00:00](acceptance/pristine-build.command.json) | [2026-11-12T04:55:53.885815+00:00](acceptance/pristine-build.result.json) | [2026-11-12 04:57:10 UTC](acceptance/pristine-build.tool-completion.json) |
| pristine-kernel | 0 | 6.271590 | [2026-11-12T04:57:10.858196+00:00](acceptance/pristine-kernel.command.json) | [2026-11-12T04:57:17.130222+00:00](acceptance/pristine-kernel.result.json) | [2026-11-12 04:58:11 UTC](acceptance/pristine-kernel.tool-completion.json) |

The unchanged driver is invoked through [run-acceptance.py](support/run-acceptance.py):

```sh
python3 _build/continuation-resource-20261112/run-acceptance.py fresh
python3 _build/continuation-resource-20261112/run-acceptance.py kernel
python3 _build/continuation-resource-20261112/run-acceptance.py pristine-build
python3 _build/continuation-resource-20261112/run-acceptance.py pristine-kernel
```

Fresh reports use a new absolute build directory. Kernel checking runs
`rocq check -o -bytecode-compiler yes` recursively with no skipped modules.
The pristine sources are recovered and hash-checked against upstream Git.
[Public inventory](acceptance/declarations.json),
[compiled sources](acceptance/compiled-sources.json),
[object map](acceptance/compiled-objects.json).
Toolchain: Rocq 9.2, Equations 1.3.2+9.2, Dune 3.23.1, OCaml 4.14.2;
[exact version commands](support/versions.json).

## Incremental feedback

The previous incremental workspace/cache was reused; all new commands and
logs are under the present gate. Five attempts comprise four successes and
one failure, with all five original tool completions retained and no timeout.
`pair01` failed because the canonical BranchingCarrierValidity dependency was
absent from the prior source-only snapshot. Its unchanged, baseline-checked
source was added to that workspace and the same candidate passed as pair02.
No proof rule or CI check was relaxed. The realization file was then extended
with beta agreement for the literal closed loop and rechecked successfully.
[Attempts](feedback-index.json), [workspace extension](support/workspace-extension.json).

## Document build and review

The unchanged build-note.sh passes; the PDF is **33 pages, down from 35**.
The source is 1,329 words shorter by whitespace count and retains every
original proof badge. All **285 badges** (78 Rocq / 207 Agda) match the source;
all **297 local targets** among 317 links exist. Remote reachability is not
claimed. The complete three-page MM0 appendix and all its source bytes are
preserved. LaTeX reports no unresolved references, missing characters,
overfull boxes or minted fallback. The full rendered document was visually
inspected, with full-size review of pages 2, 27 and 28.
[Document audit](note/audit.json), [visual review](note/visual-review.json),
[source edit](note/note-edit.diff), [all-page hashes](note/rendered-pages.json).

The first optional Python contact-sheet helper failed because Pillow is not
installed. It was replaced by local AppKit/PDFKit rendering; no package was
installed. The actual saved baseline PDF was freshly rendered for comparison,
rather than treating a nonidentical older PDF as the baseline.
[Recorded limitation](note/visual-preparation-failure.txt).
Build and inspection use the pinned source and preserve every proof and Git
state. Their actual commands, results and tool completions are archived in
`note/`. The proof audit is separate from these document checks.

The same resource domain and tower graph support generation-retaining
continuations. The constructor instance is checked; the full source machine,
internal admission and final consistency target remain open.
[Construction](CONSTRUCTION.md), [next obligations](NEXT.md).
