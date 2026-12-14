The original sealed recovery runner contains registration-audit.py but does not invoke it from its staged command path. Independent review found this omission after the root had authorized the snapshot and launched fresh build/pristine stages. No original sealed script, source snapshot, proof source, or running checker was changed or restarted.

This separately sealed additive gate records the existing registration audit's exact command, times, output, exit, and input hashes. It also verifies that the frozen snapshot retains the baseline Dune tokens and registers all 21 modules. The first run is recorded as `checks/initial`; it is not a replacement for the required final run.

After the original final.py and archive.py have succeeded and Dune is stable, run from the repository root:

```
python3 docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/release-gates/release.py check final
python3 docs/direct-r-handoff/verification/combinatory-goal5-triple-2026-10-30/recovery-2026-11-04/release-gates/release.py release
```

The release command requires the original accepted final result, complete verified acceptance archive and source references, all original runner seals, and a successful final registration check with unchanged current inputs. It writes an additional release report and artifact manifest. Root will require this report alongside the original acceptance archive. The gate does not invoke Rocq or weaken or replace any build, recursive VM-kernel, pristine, declaration-coverage, source-integrity, or Git-preservation check. Failed attempts are retained under their original evidence labels.
