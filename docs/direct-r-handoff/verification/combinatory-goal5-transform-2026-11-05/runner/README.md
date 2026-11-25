# Draft transform acceptance runner

Prepared only. No seal, source snapshot, authorization or checker is created by
this preparation. The provisional module list is Splice, Transform,
ComputedBeta and ComputedHead; root must confirm its final form.

Before sealing: fill final candidate hashes and canonical durable source origins,
update the actual dependency closure, enumerate/review every explicit declaration,
and record the exact insertion-only live Dune blocks. Set the four pending/ready
fields only after root review. The source-only snapshot contains only the selected
`.v` closure plus focused Dune configuration, never the live repository or its
verification archives. No `.vo` or other cached interface is seeded.

Root-controlled sequence:

1. `python3 seal.py --root-final-list-confirmed` (after final-list approval).
2. `python3 prepare.py`; review source-only snapshot, full explicit inventory,
   resolved versions and exact registered live Dune.
3. `python3 authorize.py --freeze-confirmed` (separate actual freeze approval).
4. Run `pristine-build`, retrieve; `pristine-kernel`, retrieve; `fresh`, retrieve;
   `kernel`, retrieve through `python3 run.py STAGE` and `python3 retrieve.py STAGE`.
   Root owns attached-session polling. Stage defaults are 600 seconds, two jobs;
   no weakening, VM omission or replay skip.
5. `python3 final.py`, then `python3 archive.py`.

Every stage, freeze, final and archive verifies source/baseline/Git seals and live
Dune registration. Live Dune must be an exact sequence of authorized inserted
complete-line blocks relative to the 1779-proof baseline and is byte-frozen after
preparation. Both direct main-audit dependencies and cumulative audit aliases are
resolved. Registration checks forbid removal of any original line; they do not
replace an actual Dune build.

Coverage retains apostrophes, explicit inductive constructors, mutual `with`
members, examples and schemes. Expected coverage is manually reviewed and sealed;
unknown record projection cases fail closed for extension rather than disappearing.
Automatically generated principles remain checked by the complete recursive kernel
replay. All new explicit declarations receive Check and Print Assumptions, with
unique matched report delimiters. The entire recursive assumption inventory must
exactly match fresh pristine commit723cf2e. Compiled sources map to frozen and live
bytes; all1779 prior proof files and HEAD/index/staged/tracked-proof diff stay fixed.

Durable evidence belongs under `combinatory-goal5-transform-2026-11-05`. Existing
proof sources are referenced by verified canonical source hashes; only previously
unarchived bytes receive a `.snapshot`. No literal dune-project/configuration path
is copied into the durable archive, avoiding accidental nested project discovery.
Focused successes do not substitute for any fresh build/kernel/pristine gate.
