# Arbitrary-guard second-projection beta

## Scope and accepted proof

The candidate extends the existing contextual interpreter, not a new pilot
or a stronger source typing relation. It retains the literal primitive
`beta-snd σ t p q`, with arbitrary `q` between its computed ranked types,
and the equation `tyOf (beta-snd σ t p q i) = q i`. The primitive signature
matches `Combinatory.agda`. `Source.beta-snd-derived` constructs the needed
source guard from `beta-fst` and the original pairing guard; no extra result
guard is required of that derived interface.

The semantic pairing guard is still derived by `pair-guard` from the child's
graph typing. `native-beta-snd` is an opaque alias of the existing native
second-projection theorem, not a new axiom. `variable-graph` is an independent
native lemma over a domain `D`, an hProp-valued relation `R`, a witness of
`R D`, and a substitution into the extended context. Its proof uses native
`sndType` and the actual image witness. It assumes no source interpreter,
graph totality, graph functionality, or preservation theorem.

Both `graph-type` clauses for `sndS` and `beta-snd` use exactly this shared
opaque helper for their left endpoint. The beta clause follows arbitrary
source `q` and the actual native beta path, filling the proposition-valued
graph using `isProp→PathP`; its right endpoint is the strict child `graph-type t`.
There is no recursive call on a constructed source projection, synthesized
type, or other non-child source term. Total graph fibres and the existing
full ranked type/substitution preservation theorems remain checked.

The frozen candidate is 390 lines (preceding source 347), SHA256
`7fd74e3fb5b182b4707bf3eb589eefd8277c48bd36ca6724abbd65f2d4944640`.
All probes edited scratch only. After ordinary and fresh acceptance, the
parent authorized integration and the live-file owner released it: the one
live contextual interpreter now matches the frozen fresh-12 snapshot exactly.
The archived patch is relative to the final-106 source, before other
concurrent law additions. No duplicate live source module is introduced.

## Toolchain and immutable commands

Agda `2.8.0-3d04bac` at `/tmp/pts-rk-agda-2.8.0.MvVO53/agda`, Cubical commit
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`. Incremental checks use the accepted
final-106 source/interfaces at `/tmp/pts-rk-combinatory-agda.p4q5Sw/source`.
Each attempt has independent copied sources, `AGDA_DIR`, and `XDG_DATA_HOME`.
All commands use `--safe --no-default-libraries` and a 3 GiB heap ceiling;
incremental checks have an exact 100-second timeout. Fresh acceptance adds
`--ignore-interfaces`, copies no interfaces, and has no timeout.

The two drivers are frozen before their first invocation and are never
edited while running. The ordinary driver accepts attempt number, candidate,
scope (`source`, `helpers`, `full`), and optional `fresh`. Source-only and
helper-only gates mechanically truncate a copied source before snapshotting;
the complete input candidate is also retained. The JSON driver uses safe
`--interaction-json --interaction-exit-on-error` with an archived `Cmd_load`
input. Interaction mode is a localization tool, not the final acceptance gate.

```sh
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/beta-snd/CHECK.sh 01 /tmp/pts-rk-beta-snd.g2UHZN/candidate.agda source
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/beta-snd/CHECK-JSON.sh 10 /tmp/pts-rk-beta-snd.g2UHZN/shared-graph.agda
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/beta-snd/CHECK.sh 11 /tmp/pts-rk-beta-snd.g2UHZN/shared-graph.agda full
bash docs/direct-r-handoff/verification/combinatory-contextual-actions-2026-10-25/beta-snd/CHECK.sh 12 /tmp/pts-rk-beta-snd.g2UHZN/shared-graph.agda full fresh
```

Each numbered directory records the full compiler command and actual exit,
UTC timestamps, exact source candidate and checked snapshot, full copied-source
manifest, and original driver. JSON logs are gzip-compressed losslessly, with
their original SHA256 and decompression comparison; no compiler caches are
archived. `RANGES.rb`, supplied by the independent diagnostic worker, maps
the recorded Unicode character ranges to source excerpts. The last range is
evidence of checker activity, not by itself proof that a clause completed.

## All attempts

Dates are 2026-10-25 UTC. Exit 124 is the recorded timeout, not a type error.
Attempts 04 and 07 intentionally use an ill-typed `zero` RHS to localize the
checker and are never considered candidate proofs.

| Attempt | UTC start–end | Exit | Scope/outcome |
| --- | --- | --- | --- |
| 01 | 15:03:13–15:03:16 | 0 | Old arbitrary-q candidate's source datatype and `tyOf` boundary only. |
| 02 | 15:03:31–15:03:33 | 0 | Source plus independent native helper, before the mutual interpreter. |
| 03 | 15:04:41–15:06:21 | 124 | Old generic variable graph; intentional bad beta graph RHS not reached within budget. |
| 04 | 15:05:02–15:05:05 | 42 | Intentional bad beta `recTm` RHS; expected Nat/term type mismatch. |
| 05 | 15:05:59–15:07:39 | 124 | JSON localization of 03; last range at ordinary `sndS` helper application. |
| 06 | 15:07:11–15:08:51 | 124 | Restores original inline `sndS` graph; advances to beta graph motive before timeout. |
| 07 | 15:07:49–15:08:03 | 42 | Original inline variable graph plus intentional bad beta graph RHS; reaches expected mismatch. |
| 08 | 15:08:19–15:09:59 | 124 | Opaque native beta path; advances to concrete left graph endpoint before timeout. |
| 09 | 15:09:42–15:10:30 | 42 | Independent-domain opaque helper only at beta endpoint: genuine Cubical boundary mismatch with still-inline ordinary variable proof. |
| 10 | 15:10:12–15:10:58 | 0 | Shares opaque helper in both clauses: full safe interactive check, checked:true and empty errors/goals/warnings. |
| 11 | 15:12:18–15:13:04 | 0 | Final comments and derived source guard; ordinary safe compiler acceptance, zero warnings. |
| 12 | 15:13:41–15:18:21 | 0 | Fresh safe acceptance: 280 seconds, 35 project modules, zero warnings; complete imported closure and frozen candidate. |

An initial final-comment `apply_patch` failed to match the old candidate's
header and made no change; the corrected patch is in attempt 11. This was
not a compiler attempt. All compiler attempts are listed above.

## Diagnosis and remaining obligations

The source datatype/`tyOf` boundary and independent helper are cheap in
isolation. The old whole-file timeout did not establish that the source
beta equation was impossible or unsafe. Interaction tracing narrowed two
native conversion costs; independent semantic inputs and opacity avoid them.
The real boundary mismatch in 09 is repaired by reusing the same checked
proof on both sides, not by weakening boundary checking or proof irrelevance.
The independent reviewer confirmed original guard fidelity and the strict-child
graph construction before fresh acceptance.

This result adds second-projection beta only. It does not establish the full
logical QIIRT interpreter, dependent S classifier, source adequacy/reflection,
direct binder-free normalization, or Church realization. Other contextual
laws developed concurrently have their own evidence and aggregate check.
