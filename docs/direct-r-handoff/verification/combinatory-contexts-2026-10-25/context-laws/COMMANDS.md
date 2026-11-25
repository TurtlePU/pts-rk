# Displayed relational images

Scope: new `agda/DisplayedImages.agda` and this evidence directory only.
No existing source, aggregate, note, shared handoff or previous evidence was
edited by this worker. No commit, index-writing operation or push.

## Result and boundary

`Image R f b` is the propositionally truncated fibre
`Σ a. (R a × b = f a)`, packaged as an `hProp`. The module proves its
identity, composition, pointwise function-congruence and singleton laws as
equalities of propositions. It also constructs image witnesses and preserves
totality, functionality and contractible total fibres (the last two require
a set-valued codomain). All inputs to these preservation lemmas are the
ordinary source-relation witnesses, not an assumed interpreter or its desired
totality theorem. The module imports no native model or source QIIRT.

These helpers were requested by the contextual-interpreter worker for
relational substitution graphs and their identity/composition/universe paths.
They do not themselves construct that interpreter. The preceding read-only
audit found native context sethood already exported by
`NormalizedNaturalModel.con-isSet`; substitution sethood/associativity and
all context-comprehension equations also already exist. No redundant native
context wrapper was added.

Final source: 80 lines, SHA256
`21645d802479f8530aafbd9ca0b89eeae1c7b84531abc7b92750b381ce9c0a72`.
Incremental attempt02 passed 13:19:25–13:19:26 UTC. Fresh attempt03 passed
13:19:42–13:20:00 UTC, exit0, no warnings or unresolved metas, using
`--safe --no-default-libraries --ignore-interfaces`. The source was frozen
before that fresh check. This is a standalone module/dependency check, not
the full project aggregate. The final audit preserves all100 preceding proof
modules; the coordinator-owned `Everything.agda` is excluded.

## Exact checks

All invocations ran from `/Users/akuklev/air/pts-rk`. In the table,
`CHECK.sh` abbreviates
`docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/context-laws/CHECK.sh`;
each invocation used `bash` followed by that exact path and listed arguments.

| Invocation | UTC start–finish | Exit | Outcome |
| --- | --- | --- | --- |
| `CHECK.sh 01 incremental` | 13:19:12–13:19:14 | 42 | Infective import: PTSPrelude uses `--guardedness`; added that standard source flag. |
| `CHECK.sh 02 incremental` | 13:19:25–13:19:26 | 0 | All image laws accepted; no warnings or metas. |
| `CHECK.sh 03 fresh` | 13:19:42–13:20:00 | 0 | Final source and fresh dependency closure accepted. |

Each attempt copies all current Agda sources into a distinct scratch tree
under `/tmp/pts-rk-displayed-images.EE9CVA`, records their hashes and freezes
the checked target. Incremental attempts copy the prior fresh101 interfaces
from `/tmp/pts-rk-combinatory-agda.fwZHwv/source`; the fresh check ignores
interfaces. Separate `AGDA_DIR` and `XDG_DATA_HOME` isolate generated data.
Pinned compiler: Agda2.8.0-3d04bac. Pinned Cubical revision:
`b150186d2544e7efeddd31e5d14a8b9ecbb100f7`.

All runs use a3GiB heap limit. Incremental commands additionally use
`/usr/bin/perl -e 'alarm 90; exec @ARGV' --`; no attempt hit this limit.
The exact expanded command, source snapshot, manifest, full log, UTC start/
finish times and actual exit status are archived per attempt. Sources were
not edited during checks. The initial failed source remains archived and
is not the accepted final file.

Final audit/archive invocations:

```sh
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/context-laws/FINAL.sh > docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/context-laws/final-check.log 2>&1
bash docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/context-laws/ARCHIVE.sh
git diff --check -- theories/CombinatoryLogic-rk/agda/DisplayedImages.agda docs/direct-r-handoff/verification/combinatory-contexts-2026-10-25/context-laws
```

`FINAL.sh` compares both accepted snapshots with the live source, checks
warnings/safety markers and compares all100 preceding proof sources with
the previous fresh aggregate. `ARCHIVE.sh` byte-compares the copied evidence
and validates its SHA256 manifest. No generated interfaces or unrelated
source trees are included in the compact archive.
