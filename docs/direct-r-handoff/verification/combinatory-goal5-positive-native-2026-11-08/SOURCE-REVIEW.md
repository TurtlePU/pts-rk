# Independent review of the native beta-return component

Root reviewed the six final source files, their actual inputs and conclusions,
and the independent declaration/dependency inventory. All six modules pass
[fresh acceptance](acceptance/final.json), with all 137 explicit public reports
closed and the full recursive assumption inventory equal to pristine upstream.
Exact commands and retained attempts are recorded in [COMMANDS.md](COMMANDS.md).
The [construction](CONSTRUCTION.md) gives the detailed mathematical scope.

## What is now constructed

- `PositiveNormalizationPartialSoundness.workers_safe` discharges the callback
  invariants for the existing concrete all-rank application/substitution
  workers. Successful returns preserve the original Boolean certificate
  checks. No source typing, well-formed context, classifier bound or completed
  target check is assumed. Those premises still belong to the separate
  success/admission proof. The mutual proof covers annotated constructors,
  binder lifting, selected variables and literal weak-head targets.
- `PositiveNormalizationTraceAgreement.beta_return_actual` uses that partial
  soundness to derive checking of the completed substitution child, identifies
  the actual application result, and constructs its checking trace and raw
  acceptance. Its premises include the successful child computation, not the
  checking result to be proved. The external trace admits a false mismatch
  case and propagates arbitrary child answers; it is not a truth-only trace.
- `PositiveNormalizationFrameCode.applied_quote_beta` proves that the native
  three-input program returns the literal serialization of
  `NExpand (WBeta da du) q`. Its output tree has exactly
  `6 + code_size da + code_size du + code_size q` nodes. This is a bound on
  that returned tree, not on time, trace length or the preceding computation.
- `PositiveNormalizationNativeTrace.constructor_typed` checks all ten native
  clauses in the original annotated typing judgment. The W-beta clause uses
  the existing independent source-substitution relation, retaining its exact
  target. Neither final normalization nor a target-checking oracle supplies
  these clauses. Native numeral/scope and total parser adequacy are not
  claimed by this partial trace family.
- `PositiveNormalizationNativeValidity.guard_typed` folds the trace to
  Boolean canonicality, including its false leaf. The motive is
  `Unit3 -> Can2 answer` at rank 4. A supplied truth field does not replace
  the guard construction.
- `PositiveNormalizationNativeFrame.completion_typed` constructs the checking
  trace at the actual three-input program output, from independent
  substitution evidence and three child checking traces. Its
  `validity_typed` derives low `Holds` from child truth, using guards obtained
  from those traces. The complete output trace and output truth are not
  inputs. The validity conclusion itself is truth of the answer; the
  completion theorem associates that answer with the computed output.

The native trace fibres have rank 16. The three leaf constructor types have
rank 16; recursive constructors, answer guards and the complete frame types
have rank 17. The frame's code-building operation has type rank 4 and
`Holds` remains rank 1. These distinct ranks are retained in the note.

## Boundaries that remain essential

The completed child certificate `q` and its trace are previous recursive
state, not a proof that every admitted source can produce that state. The
native frame contains no resource index, no total raw validator and no
general worker iteration. External/native clause correspondence is not a
formal native quotation-realization theorem. In particular, the U4 motive
of `Gen4` cannot simply be instantiated with this U16 trace; no admission
bridge doing so has been proved. An opened-algebra or bounded-history
construction may address the interface. No general impossibility result is
asserted.

Accordingly, the next implementation must establish reusable worker
transitions/iteration and trace availability with the resource measure,
rather than add a source field that assumes accepted outputs or an entire
successful history. Internal source admission, resource elimination, the
exact typed-equality trace comparison and the closed `J(NAT(C))` inhabitant
remain open. This closes a concrete beta-return component of the first
remaining obligation, not the whole obligation or goal 5. Goal 4 is unchanged.

## Verification boundary

All six files are additive. No original calculus, existing producer,
checker, prior proof file or ZFC reference source was changed. Their only
build registration is the reviewed six-module insertion and cumulative
`positive-native-audit` alias. The independent inventory includes all 137
explicit declarations, enum constructors and mutual Scheme members; the
complete recursive kernel audit also covers generated declarations. Exact
source hashes, complete assumptions and preserved prior-file checks belong
to the fresh acceptance evidence, not to a cached focused success.
