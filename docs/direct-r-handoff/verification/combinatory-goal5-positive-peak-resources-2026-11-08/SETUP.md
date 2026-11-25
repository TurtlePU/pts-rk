# Peak-syntax and primitive-work resources: protected setup

The baseline freezes **2,379 prior proof files**, **103 original core/ZFC files**, **14 configurations**, six vendor files and HEAD/index/staged bytes. The ZFC reference matches PR #1 `ffa7131` byte-for-byte. Baseline Dune is `c284c128a5fe6af60051a180e573a882835f24447d7b1afc3ac6668c01675a70`. Git reads use `GIT_OPTIONAL_LOCKS=0`; existing dirty and staged work is preserved.

[Setup](setup/setup.json), [preservation](setup/preservation-after-setup.json) and [baseline](setup/baseline/baseline.json) retain exact commands, times, exits and hashes. All **233 acceptance artifacts/78 canonical references** and **42 note-v3 artifacts/24 references** authenticate against the previous accepted gate. Live frozen sources and TeX/PDF match. Prior archives were neither changed nor copied wholesale.

The default pool provides **207 exact source/object pairs across 16 accepted caches**, including the latest `_build/positive-refined-resources-20261108/audit/fresh-build/default` with 57 source files. The earlier 34-source all-stage execution and 36-source producer/stratification closures remain available. ContextLookupCodes, SerializationBounds, RankCompression and the accepted output bounds are authenticated in the pool; no prerequisite compiler was needed for setup. [Cache origins](setup/baseline/cache-origins.json) bind object hashes to actual accepted manifests. Matching source bytes alone never authenticate an object.

Use a new attempt label for each focused check:

```sh
python3 _build/positive-peak-resources-20261108/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Add `--prepare-only` for source/dependency discovery without a proof compiler. Add `--cache _build/positive-peak-resources-20261108/PEER/build/default` for each successful new peer. The helper freezes the actual candidate/import closure and every prior proof/config/vendor/Git byte, recording concurrent additive siblings separately. It uses the unchanged pinned `tools/check-rocq-dev.sh`, original library names and exact authenticated warm pairs. [The only helper change](setup/helper-template.diff) is this task's path.

The draft feedback archivers retain derived receipt-summary counts and wording from this task's actual checked inventory. The unused old worker-specific successful-recovery exception is removed. Documented failed-result recoveries, if any occur, remain explicitly distinct from original tool receipts; every successful final focused attempt requires an actual completion receipt. [Template references and prior receipt summary](setup/template-references.json) preserve the previous immutable evidence and explain this correction.

Verified versions are Rocq core/runtime **9.2.0** (banner 9.2), OCaml **4.14.2**, Dune **3.23.1**, Equations **1.3.2+9.2**, and Stdlib **9.1.0**. Scoped status/diffs and exact tool outputs are retained. Baseline capture exited 0 (session 61345, completion `f47933`); syntax/help checks pass. No compiler, registration, seal, acceptance snapshot or fresh stage was launched by setup. Candidate owners may run separately authorized checks.

The continuation starts stage-zero peak-syntax and primitive-work bounds, reusing the already separated returned-certificate and call-count bounds. Higher-stage joint estimates and the arithmetic-domain comparison remain open. No domain compatibility or internal consistency follows from setup. Final acceptance must retain exhaustive independent declaration reports, a source-only fresh build, full recursive VM, fresh pristine comparison, exact source/object/Dune checks and strict preservation. Cached checks remain feedback only.
