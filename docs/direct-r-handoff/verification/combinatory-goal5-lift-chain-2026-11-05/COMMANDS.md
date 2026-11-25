# Iterated zero-cutoff lifting — accepted, 5 November 2026

Eight new modules pass [fresh acceptance](acceptance/final.json):145 public
declarations closed,405 total closed reports and113 compiled/frozen/live source
matches. Full recursive VM replay has exactly the fresh pristine723cf2e
assumption inventory: inherited functional extensionality only, with no unsafe
entry. All1793 prior proofs, eight candidate hashes, HEAD/index/staged state and
tracked-proof diff are preserved. The live Dune registration is insertion-only,
and the focused alias is reached by the cumulative audit alias.

| Stage | Seconds | Exit | Evidence |
| --- | ---: | ---: | --- |
| Pristine build | 3.181576 | 0 | [Command](acceptance/pristine-build.command.json), [result](acceptance/pristine-build.result.json) |
| Pristine recursive VM | 6.724967 | 0 | [Command](acceptance/pristine-kernel.command.json), [result](acceptance/pristine-kernel.result.json) |
| Fresh candidate build | 2091.019388 | 0 | [Command](acceptance/fresh.command.json), [result](acceptance/fresh.result.json) |
| Full recursive VM | 2598.408150 | 0 | [Command](acceptance/kernel.command.json), [result](acceptance/kernel.result.json) |

All process results were retrieved separately; their retrieved.json files record
those observations. Kernel replay preserved every compiled object byte. The
runner uses the original library names with parent-first -Q bindings, full
recursive checking and VM validation. No interfaces were seeded into the fresh
absolute build directory. Toolchain: Rocq9.2, OCaml4.14.2, Dune3.23.1 and
Equations1.3.2+9.2; [versions](acceptance/versions.log). This is the complete
candidate dependency closure, not full-repository CI or an unchanged Agda/MM0
rebuild. All task checkers have completed.

The179-artifact acceptance archive and134 canonical source references verify;
24 runner files are sealed. Existing source bodies are referenced by hash rather
than copied into every stage. The one-shot commands were:

```bash
python3 _build/resource-lift-chain-20261105/audit-runner/seal.py --root-final-list-confirmed
python3 _build/resource-lift-chain-20261105/audit-runner/prepare.py
python3 _build/resource-lift-chain-20261105/audit-runner/authorize.py --freeze-confirmed
python3 _build/resource-lift-chain-20261105/audit-runner/run.py pristine-build
python3 _build/resource-lift-chain-20261105/audit-runner/retrieve.py pristine-build
python3 _build/resource-lift-chain-20261105/audit-runner/run.py pristine-kernel
python3 _build/resource-lift-chain-20261105/audit-runner/retrieve.py pristine-kernel
python3 _build/resource-lift-chain-20261105/audit-runner/run.py fresh
python3 _build/resource-lift-chain-20261105/audit-runner/retrieve.py fresh
python3 _build/resource-lift-chain-20261105/audit-runner/run.py kernel
python3 _build/resource-lift-chain-20261105/audit-runner/retrieve.py kernel
python3 _build/resource-lift-chain-20261105/audit-runner/final.py
python3 _build/resource-lift-chain-20261105/audit-runner/archive.py
```

Focused evidence retains successful checks, elaboration failures, bounded
180s timeouts, a deliberately interrupted application check and its rejected
lock-bound restart. [Root feedback](ROOT-FEEDBACK.md) states the exact retrieval
limitations without reconstructing missing timestamps. Explicit map/fold_left
reduction and original typed substitution kept large closed terms symbolic;
no statement, program, PTS rule or acceptance gate was weakened. Other evidence:
[core](worker-core/manifest.json), [generation](worker-generation/manifest.json),
[realization](worker-realization/manifest.json),
[runner review](runner-review/manifest.json).

The current [refined PDF](note-refinement/audit.json) passes build31.978s and
inspection41.976s:34 pages,271 badges,283 local links and all2265 original proof
inputs unchanged. The224-word native-component block retains every mathematical
claim while removing a one-line continuation onto page29. The initial
[66-artifact note audit](note/audit.json) remains intact, including its page-footer
content-test failure; the refined archive has54 artifacts. No preamble or
formatting change was used to fix the paragraph.

Four concurrent new self_interpreter sources appeared outside the audited
closure and the note's document inputs. The sealed final audit explicitly
[records them](acceptance/additional-live-proofs.json). They remain untouched and
are not accepted by this gate. The [addendum](concurrent-proof-addendum.json)
reconciles exactly those four hashes:1801 audited baseline/candidate proofs stay
unchanged, with four additional sources accounted separately; likewise2265 note
proof inputs remain unchanged plus those four additions. No unrelated-code PDF
rebuild is needed. The prior postcheck script and its narrowly scoped additive
review are retained under [concurrent-additions](review/concurrent-additions/manifest.json).
The final [postcheck](FINAL-CHECK.json) verifies the complete current inventory,
all accepted artifacts and the current note/PDF without accepting those extras.

The result is an independent arbitrary-count lifting chain, actual base-to-final
Analysis/generation programs and exact standard selected-clause integration.
It does not supply a total native chain producer from Num/Gen, arbitrary Selected
semantic extraction, general substitution or forward Valid. The
[next gate](NEXT.md) starts with unselected variables and independent annotated
source substitution. Original-PTS adequacy, Bottom separation, uniform internal
soundness and the exact consistency inhabitant remain open. No staging, commit
or push was performed.
