# Joint quantitative resources: protected setup

The baseline freezes **2,384 prior proof files**, **103 original core/ZFC files**, **14 configurations**, six vendor files, and HEAD/index/staged bytes. The ZFC reference matches PR #1 `ffa7131` byte-for-byte. Baseline Dune is `67c8afb838268721c7cdb6ae6d84b33424170b1d03d5c6cb9d3fb88b4dca3688`. Git reads use `GIT_OPTIONAL_LOCKS=0`; existing dirty and staged work is preserved.

[Setup](setup/setup.json), [preservation](setup/preservation-after-setup.json) and [baseline](setup/baseline/baseline.json) retain exact commands, times, exits and hashes. All **163 prior acceptance artifacts/77 canonical references** and **42 note-v3 artifacts/24 references** authenticate. Live frozen sources and the TeX/PDF match. Prior archives are unchanged and are not copied wholesale.

The pool supplies **212 exact source/object pairs across 17 accepted caches**, including `_build/positive-peak-resources-20261108/audit/fresh-build/default` with all 56 latest sources. Earlier all-stage execution, source producer, rank compression and native witness dependencies remain available. [Cache origins](setup/baseline/cache-origins.json) bind every object to accepted evidence; source equality alone is insufficient.

Use a fresh attempt label for every focused check:

```sh
python3 _build/positive-joint-resources-20261108/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Add `--prepare-only` for dependency discovery without a proof compiler. Supply each successful new peer explicitly with `--cache _build/positive-joint-resources-20261108/PEER/build/default`. The helper freezes the actual candidate/import closure and all prior proof/config/vendor/Git bytes, recording concurrent additive siblings separately. It uses the unchanged `tools/check-rocq-dev.sh`, original namespaces and authenticated warm objects. [Its only change](setup/helper-template.diff) is the task path. Record actual launch, completion and retrieval separately, retain every failed source/log, and keep long commands attached and polled.

The feedback archivers derive counts and receipt prose from this task's actual inventory. No old worker-specific receipt narrative is inherited. Failed-result recovery, if necessary, must remain explicitly distinct from an original completion receipt; every final successful focused version requires its actual receipt. [Template references](setup/template-references.json) pin the accepted machinery.

Verified versions are Rocq core/runtime **9.2.0** (banner 9.2), OCaml **4.14.2**, Dune **3.23.1**, Equations **1.3.2+9.2**, and Stdlib **9.1.0**. Baseline capture exited 0 (session 81408, completion `f0e315`); helper syntax/help checks pass. No proof compiler, registration, seal, acceptance snapshot or fresh stage was launched by setup. Candidate owners may run separately authorized checks.

This continuation targets the complete quantitative contract from [the current roadmap](../combinatory-goal5-positive-peak-resources-2026-11-08/NEXT.md), including higher grades, source composition, original stored stages, transformed subjects and native witnesses, followed by the supplied-resource comparison. Finishing the next pair of workers alone does not finish that step. Candidate scope remains open until the mathematical interfaces are settled. Setup makes no arithmetic-domain or internal-consistency claim.

Fresh acceptance must retain exhaustive independent declaration coverage, a new source-only build, complete recursive VM checking, fresh pristine comparison, exact source/object/Dune checks and strict preservation of all prior inputs. Cached successes remain incremental feedback only.
