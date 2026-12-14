# Failure-capable observational worker: protected setup

This records the initial preparation. The subsequent [commands and results](COMMANDS.md)
track candidate checks, fresh acceptance and the separate note audit.

The baseline preserves all **2,326 existing proof files**, the **103 original core/ZFC files**, all **14 configuration files**, and the existing HEAD/index/staged state. The prior re-entry-revision acceptance has no intervening proof changes. The setup performs no live proof, Dune, note, or handoff edits.

[Baseline and setup metadata](setup/setup.json) record the pinned Rocq 9.2.0, OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2, and Stdlib 9.1.0 environment. [Cache provenance](setup/baseline/cache-origins.json) authenticates **143 distinct accepted source/object pairs** from six prior gates. Source equality alone is insufficient to reuse an object.

The focused command is:

```sh
python3 _build/resource-failure-reentry-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Use a new label for every attempt. Add `--cache _build/resource-failure-reentry-20261107/PEER/build/default` for each successful new peer needed by the import closure. Owners retain actual tool-session retrieval records in their worker directory. The unchanged `tools/check-rocq-dev.sh` runs in a source-only focused workspace with authenticated external warm objects. Candidate/dependency bytes, core/ZFC, configuration, and Git are guarded; unrelated additions are observed separately.

The [prepare-only readiness check](setup/readiness/result.json) resolved the accepted observational graph's 54-source closure without invoking a proof compiler. Its workspace contains no compiled objects and no build directory was created.

The concrete failure regression additionally needs unchanged `ResourceAnalysisBeta`, then `ResourceSubstitutionOrder`, then `ResourceSubstitutionFailure`. Their exact objects are absent from the accepted pool, so bounded focused checks must rebuild them and preserve every attempt. The [older transform assessment](setup/review/legacy-transform-cache.json) records why unauthenticated legacy objects are not silently reused.

The previous [reviewed acceptance runner](setup/audit-template-reference.json) is a reference only. Once candidates and registration are stable, the new acceptance gate still requires exact dependency/declaration discovery, independent review, a source-only fresh build, full recursive VM checking, and a fresh pristine assumption comparison. No new acceptance is claimed by this setup.
