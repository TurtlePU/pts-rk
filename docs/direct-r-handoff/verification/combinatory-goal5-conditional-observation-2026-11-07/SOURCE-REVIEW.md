# Conditional-observation source review

The proposed library source has SHA256
`c5be631a16f520e4b7b8d77a67be0f9795c861c7c4d9b96aea6c36319f8f2ec7`.
It is frozen at
`_build/resource-conditional-observation-20261107/candidate/ResourceConditionalObservations.v`.
Only the initial comment differs from the successful isolated pilot source
`6667d1b9dec9da888031eddda97f949274b4fa999fc9a3cb9a608f86bd0dde45`.
Every byte from the first `From Stdlib` through the end is identical; that
suffix has SHA256
`bc9145da850cab9006e36734a344b9de86140f4aff6585fcfbc843981c6b2dc2`.
The pilot's original source, snapshots, attempts and retrieval receipts remain
unchanged. The new comment removes scratch-only status and retains the low
payload, operational-data and soundness limitations.

An independent source inventory finds **27 public declarations: 19 definitions
and eight theorems**. It includes all five basic aliases, the `Good` family and
its templates, every argument/field template, all three consumers and their
types, and all eight sorting/typing theorems. There are no local declarations,
new axioms, admitted statements or hidden extra public declarations.

The eight explicit assumption reports in the pilot were closed. The `Good`
family's full type is U2 and its fibres are U3; the guard, conditional-work and
conjunction programs have full types in U4. The source does not prove six-rule
closure, a generic upgrade from separate guard/work evidence, a native worker,
stream re-entry or original-typing soundness. Its payload is `P:U0`, excluding
actual `C:U3` outputs and state functions.

The exact final-header candidate subsequently passed focused compilation in
the final `PTSrk.SelfConsistency` namespace: new gate `feedback/checks/01`,
exit0, 0.556649 seconds, eight closed explicit assumption reports. Its object
hash is `ed48e85b43e8d2a80fcae658539441b87063d50aa546ed344741f26a8f5d634e`;
the operator's actual session 2237 retrieval receipt is retained there.
That check was warm feedback. At the initial review the candidate had not
yet been promoted into live sources or registered in Dune.

The generic draft runner review found only task/audit path and name changes
in its 14 Python scripts. Source-only fresh compilation, complete recursive VM
checking, fresh pristine inventory comparison, exact compiled source/object
coverage, all-public reports and scoped protection checks remain intact.
The 27-item expected coverage exactly matches the independent inventory.
At that draft review, discovery and sealing were pending and the 29-source
closure was still a prediction. An independent read-only check found all
2,329 prior proof hashes and the then-current Dune file unchanged.

The final source was subsequently promoted and accepted by the separate normal
gate. [Acceptance](acceptance/final.json) records 29 compiled source inputs,
30 unchanged objects, all 27 public declarations closed, complete recursive
VM checking and exact agreement with the fresh pristine inventory. The
[release guard](acceptance/release-final.json) confirms all 2,329 prior proofs
unchanged, no unexpected added proofs and the exact promoted candidate.
The independent source-only review preserves its prelaunch zero-object
observation separately from later checks during authorized builds; its own
diagnostic assertion failures are retained in the review evidence. No proof
or audit source changed to address those reviewer-only checks.

Machine-readable review evidence is under
`_build/resource-conditional-observation-20261107/review/`:
`candidate-header-change.json` and `candidate-public-inventory.json`.
