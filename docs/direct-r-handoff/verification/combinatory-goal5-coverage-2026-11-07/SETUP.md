# Source-coverage continuation: protected setup

This setup freezes **2,332 prior proof files**, **103 original core/ZFC files**, **14 configuration files**, and HEAD/index/staged state. No proof bytes changed since roadmap acceptance. Dune is pinned at `7468632f454ba9ccb1ded596b054093528a4fb3728747ca1d282b644912c717c`.

[Setup metadata](setup/setup.json) and [cache origins](setup/baseline/cache-origins.json) authenticate **154 distinct source/object pairs** across nine accepted gates. The newest roadmap closure supplies 45 pairs, including the two new descent/termination modules and unchanged ComputedHead/HeadReduction. The failure and Good closures supply 112 and 29 pairs. All declared key dependencies are available; old archives are referenced without mutation or wholesale copying.

Once a candidate is selected, use:

```sh
python3 _build/resource-coverage-20261107/feedback/check.py WORKER LABEL MODULE --seconds 60
```

Every attempt needs a fresh label. Add each successful new peer with `--cache _build/resource-coverage-20261107/PEER/build/default`. The helper differs from the accepted previous version only in its task path. It uses the unchanged pinned driver, original namespaces, `rocq c -time`, source-only focused workspaces and authenticated external warm pairs. Source equality alone does not authorize an object. Retain actual tool completion/retrieval receipts separately from internal postchecks.

A [prepare-only readiness check](setup/readiness/result.json) resolved the existing accepted HeadTermination module's **45-source closure**. Actual session 53576 returned exit 0 and was retrieved. No proof compiler ran, no workspace object exists, and no build directory was created. This does not select a new proof scope.

The pinned versions remain Rocq core/runtime 9.2.0 (banner 9.2), OCaml 4.14.2, Dune 3.23.1, Equations 1.3.2+9.2 and Stdlib 9.1.0. Exact command output and dirty-worktree observations are retained in the baseline. Candidate/Dune/fresh-acceptance scope is unselected. Future acceptance must preserve exhaustive reports, source-only fresh compilation, complete recursive VM checking, exact fresh-pristine inventory comparison and all prior proof/configuration/Git bytes. Setup changes no live proof, Dune, handoff, note or PDF.
