# Structural lifting acceptance — passed

All22 new modules passed fresh acceptance:527 explicit declarations/all closed,
773 total closed reports and107 compiled/frozen/live matches. All1730 prior
proof sources and HEAD/index/staged diff are unchanged; no staging/commit/push.
The complete recursive assumption inventory equals pristine
`723cf2ec61c737ae82ba33d2e7db44f650122b0e`: only inherited dependent functional
extensionality, no new axioms or unsafe entries.
[Final result](acceptance/final.json), [retrieved archive](acceptance/retrieved.json).

Runner: `/tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh`.
The exact scripts, stage commands, versions, timestamps and logs are retained
under [acceptance](acceptance/). Rocq9.2, OCaml4.14.2, Dune3.23.1 and
Equations1.3.2+9.2 use the pinned repository environment.

1. `python3 /tmp/pts-rk-resource-lifting-acceptance-20261030/registration-audit.py` — passed; additive Dune registration, all old registrations retained.
2. `bash /tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh prepare --freeze-confirmed` — passed; source-only snapshot with fresh absolute build directory and exact source/HEAD/index baselines.
3. `bash /tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh build` — exit0,2034s,17:05:15–17:39:09 UTC; completion retrieved17:40:05.325. All527 explicit declarations are closed;773 total closed reports.
4. `bash /tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh pristine` — build exit0,3s,17:05:15–17:05:18; recursive kernel exit0,7s,17:05:18–17:05:25. Both completions retrieved17:06:33.618 UTC.
5. `bash /tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh kernel` — full recursive VM check, exit0,2759s,17:40:05–18:26:04; completion retrieved18:26:11.813 UTC.
6. `python3 /tmp/pts-rk-resource-lifting-acceptance-20261030/retrieve.py kernel` and `bash /tmp/pts-rk-resource-lifting-acceptance-20261030/AUDIT.sh final` — accepted18:26:12.873 UTC. Build and both pristine retrievals were recorded before this final check.
7. `python3 /tmp/pts-rk-resource-lifting-acceptance-20261030/archive.py` — archived and verified64 artifacts,117 canonical source references and107 compiled sources. All results retrieved; no active checker.

The full recursive VM check retains generated declarations and transitive
dependencies. Exact compiled/frozen/live hashes match;854 other Rocq proofs
and all1730 pre-turn Rocq/Agda proofs are unchanged. No cached result supplies
fresh declaration or kernel evidence. This is focused acceptance, not full
repository CI; unchanged Agda/MM0 builds were not rerun.

Focused evidence: [external shift](worker-shift/RESULT.md),
[external triple](worker-triple/RESULT.json),
[source/index lifting and standard coverage](worker-source-lifting/RESULT.txt),
[native analysis lifting](worker-analysis-lift/RESULT.md),
[generation](worker-generation/RESULT.json),
[comparison wrapper](worker-arrow/RESULT.md).
The [runner/source review](worker-arrow/REVIEW.md) records reviewed hashes.
Focused checking retained the180s default; failed versions/timeouts are retained.
Final type/body factoring changes no mathematical premise or acceptance gate.

The [PDF audit](note/audit.json) is separate: build28.734s/exit0,
PDFKit36.154s/exit0,33 pages rendered,64Rocq/207Agda badges,303links,
283local targets verified;20 external links were not fetched. Pages1,27–29,33
were visually reviewed. Exact commands, source/PDF hashes and artifacts are
retained in [note](note/).

The completed local gate is structural lifting with actual generation and
comparison wrapping. The [complete native three-occurrence assembly](NEXT-THREE-OCCURRENCE.md),
general resource substitution, original-PTS adequacy, Bottom separation and the
exact internal consistency theorem remain separate obligations.

After the documentation update,
`python3 docs/direct-r-handoff/verification/combinatory-goal5-lifting-2026-10-30/POSTCHECK.py`
passed (exit0). The [read-only preservation report](postcheck.json) rechecks
archive/reference hashes, compiled/live sources, all prior proofs, Git state,
and the audited note/PDF without rerunning proof checks.
