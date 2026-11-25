# Roadmap continuation: protected setup

The new baseline preserves all **2,330 prior proof files**, **103 original core/ZFC files**, **14 configuration files**, and HEAD/index/staged state. There are no intervening proof changes since the accepted conditional-observation gate. Current self-consistency Dune is pinned at `7d509a16ff20d80fc619ca0fb5a7a66af7a35fdff4b35755e8ca56aa67155a20`.

[Setup metadata](setup/setup.json) and [cache origins](setup/baseline/cache-origins.json) authenticate **150 distinct accepted source/object pairs** across eight gates. The latest failure-re-entry and conditional-observation caches contribute 112 and 29 exact pairs respectively. Good, all three failure modules, and their actual dependencies are available. The older `ResourceSubstitutionComputedHead` object is absent from this authenticated pool; if selected, its unchanged missing prerequisites must be checked through bounded feedback rather than silently importing unauthenticated objects.

The reusable command, once a candidate is selected, is:

```sh
python3 _build/resource-roadmap-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Use a fresh label for every attempt. For new peer dependencies, pass every required successful peer explicitly with `--cache _build/resource-roadmap-20261107/PEER/build/default`; source equality alone does not authenticate an object. Keep actual tool completion/retrieval receipts separate from the helper's internal postchecks. The unchanged `tools/check-rocq-dev.sh` runs in a source-only focused workspace with exact external warm pairs and `rocq c -time`. All candidates/imports, original core/ZFC, configuration and Git are guarded; outside proof changes are observed separately, while final release must preserve the prior proof baseline.

A [prepare-only readiness check](setup/readiness/result.json) resolves the existing accepted Good module's **29-source closure**. Its actual tool exit 0 was retrieved; no proof compiler ran, no workspace object exists, and no build directory was created. This check selects no new mathematical scope.

The pinned environment is Rocq core/runtime 9.2.0 (banner `9.2`), OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. Exact command outputs are retained in the baseline.

[Previous acceptance/release machinery](setup/acceptance-template-references.json) is referenced without copying old archives. Candidate scope, registration and acceptance stages remain unselected. Once reviewed, acceptance must retain a source-only fresh build, full recursive VM checking, exhaustive public reports, fresh pristine comparison, exact source/object matching and preservation of all prior work. Setup changes no live proof, Dune, handoff, note or PDF.
