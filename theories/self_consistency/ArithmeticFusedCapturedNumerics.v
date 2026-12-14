(** Fund a captured body's call from the ACTUAL physical frame. The small
    original source reserve, compact worker and stored envelope are reused;
    elapsed/local horizon arithmetic pays the inherited affine clock. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticTreeCodes
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticScopeCarrier
 ArithmeticWorkerConstructionSetup ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice
 ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice ArithmeticFusedFutureObserverChoice
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedZeroSelection
 ArithmeticFusedClosureBudget ArithmeticFusedClosureBinderBudget ArithmeticFusedAtomicAppendBudget ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroReentry
 ArithmeticJointFrameSyntax ArithmeticJointWorkerState ArithmeticJointWorkerData ArithmeticJointWorkerIteration
 ArithmeticJointWorkerReserve ArithmeticJointWorkerRestartReserve ArithmeticJointWorkerRestartState
 ArithmeticFusedReentryCarrier ArithmeticUniformRawReplacement ArithmeticSupportedLiftActions ArithmeticFusedZeroSelectionActions ArithmeticVariableListBounds.
Module ArithmeticFusedCapturedNumerics.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module R:=ArithmeticFusedReentryCarrier.ArithmeticFusedReentryCarrier.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Definition base s:=B.base (E.origin s) (E.worker s).
Definition old_log s:=B.logarithm (E.worker s) (E.original_ctx s) (E.original_target s).
Definition log s v:=ArithmeticJointWorkerIteration.budget (old_log s) (Succ (E.tick v)).
Definition data O s v:=ArithmeticJointWorkerReserve.data_limit (log s v) (normal_bound O).
Definition helpers O s v:=ArithmeticJointWorkerReserve.helper_limit (base s) (log s v) (normal_bound O) (normal_bound O).
Definition entry s:=ArithmeticFusedClosureBinderBudget.entry (E.bound s).
Definition raw O s:=ArithmeticFusedZeroBinderBudget.data (entry s) (normal_bound O).
Definition width O s:=ArithmeticUniformRawReplacement.size (raw O s).
Definition carrier s:=V.reentry (E.origin s) (E.worker s) (E.width s) (E.bound s) (E.price s) (E.duration s)
 (B.data (E.worker s) (E.original_ctx s) (E.original_target s) (E.duration s)).
Lemma base_ren s f:rename_term f (base s)=base (E.move_setup f s).
Proof. unfold base;rewrite B.base_ren;reflexivity. Qed.
Lemma old_log_ren s f:rename_term f (old_log s)=old_log (E.move_setup f s).
Proof. unfold old_log;rewrite B.log_ren;reflexivity. Qed.
Lemma log_ren s v f:rename_term f (log s v)=log (E.move_setup f s) (E.move_frame f v).
Proof. unfold log;rewrite ArithmeticSupportedLiftActions.budget_rename,old_log_ren;reflexivity. Qed.
Lemma data_ren O s v f:rename_term f (data O s v)=data (rename_parameters f O) (E.move_setup f s) (E.move_frame f v).
Proof. unfold data;rewrite ArithmeticSupportedLiftActions.data_limit_rename,log_ren;reflexivity. Qed.
Lemma helpers_ren O s v f:rename_term f (helpers O s v)=helpers (rename_parameters f O) (E.move_setup f s) (E.move_frame f v).
Proof. unfold helpers;rewrite ArithmeticSupportedLiftActions.helper_limit_rename,base_ren,log_ren;reflexivity. Qed.
Lemma entry_ren s f:rename_term f (entry s)=entry (E.move_setup f s).
Proof. unfold entry,ArithmeticFusedClosureBinderBudget.entry;
 rewrite ArithmeticVariableListBounds.exponent_rename,ArithmeticFusedRankOneReplaySyntax.sibling_ren;reflexivity. Qed.
Lemma raw_ren O s f:rename_term f (raw O s)=raw (rename_parameters f O) (E.move_setup f s).
Proof. unfold raw;rewrite ArithmeticFusedZeroSelectionActions.budget_data,entry_ren;reflexivity. Qed.
Lemma width_ren O s f:rename_term f (width O s)=width (rename_parameters f O) (E.move_setup f s).
Proof. unfold width;rewrite ArithmeticUniformRawReplacement.size_rename,raw_ren;reflexivity. Qed.
Lemma carrier_ren s f:rename_term f (carrier s)=carrier (E.move_setup f s).
Proof. unfold carrier;rewrite V.reentry_ren,B.data_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition normal_old G O:derives G (Le (normal_bound O) (ArithmeticFusedZeroSelection.old O)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Scope [normal_bound O;normal_bound O] 0)|].
 unfold ArithmeticFusedZeroSelection.old;ArithmeticFusedZeroSelection.pick. Defined.
Definition syntax_old G O:derives G (Le (syntax_bound O) (ArithmeticFusedZeroSelection.old O)).
Proof. unfold ArithmeticFusedZeroSelection.old;ArithmeticFusedZeroSelection.pick. Defined.
Definition syntax_base G s:derives G (Le (syntax_bound (K s)) (base s)).
Proof. unfold base,B.base,R.base;ArithmeticFusedZeroSelection.pick. Defined.
Definition normal_base G s:derives G (Le (normal_bound (K s)) (base s)).
Proof. unfold base,B.base,R.base;ArithmeticFusedZeroSelection.pick. Defined.
Definition entry_base G s:derives G (Le (entry_bound (K s)) (base s)).
Proof. unfold base,B.base,R.base;ArithmeticFusedZeroSelection.pick. Defined.
Definition base_carrier G s:derives G (Le (base s) (carrier s)).
Proof. unfold carrier,V.reentry;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply R.helpers]. Defined.
Section Physical.
Context (G:list formula) (O:parameters) (s:E.setup) (v:E.frame)
 (WM:derives G (Le (E.width s) (E.bound s)))
 (FUND:derives G (ArithmeticFusedFutureCompactChoice.funded (E.maps s) (E.worker s) (E.width s) (E.duration s)))
 (START:derives G (E.start s v))
 (OLD:derives G (Le (ArithmeticFusedZeroSelection.old O) (E.width s))).
Let H:=E.duration s.
Let i:=E.tick v.
Let b:=old_log s.
Let L:=E.clock v.
Let C0:=E.cost v.
Let N:=E.physical s.
Let CAP:=and_right _ _ _ (and_right _ _ _ FUND).
Let FR:derives G (ArithmeticJointFrameSyntax.frame (E.source s) (E.target s) N (base s) b H i L C0
 (E.source_depth v) (E.original_ctx s) (E.target_depth v) (E.original_target s)
 (E.passed v) (E.arity v) (E.domain v) (E.depth v) (E.context v)):=ltac:(field START).
Let NU:=and_left _ _ _ FR.
Let REPLAY:derives G (ArithmeticFusedFutureLiftedReplay.input (E.classifier s) N (K s) (E.bound s)
 (E.arity v) (E.domain v) (E.depth v) (E.env v)):=ltac:(field START).
Let ROOM:=and_left _ _ _ REPLAY.
Definition elapsed:derives G (Le (E.tick v) (E.duration s)).
Proof. exact (and_left _ _ _ (and_right _ _ _ NU)). Defined.
Definition worker_conditions:derives G (conditions (K s)).
Proof. field ROOM. Defined.
Definition width_worker:derives G (Le (E.width s) (worker_bound (K s))).
Proof. field CAP. Defined.
Definition width_syntax:derives G (Le (E.width s) (syntax_bound (K s))).
Proof. field CAP. Defined.
Definition width_visible:derives G (Le (E.width s) (E.bound s)).
Proof. exact WM. Defined.
Definition normal_visible:derives G (Le (normal_bound O) (E.bound s)).
Proof. eapply transitive;[apply normal_old|eapply transitive;[exact OLD|exact width_visible]]. Defined.
Definition source_base:derives G (Le (ArithmeticFusedZeroSelection.old O) (base s)).
Proof. eapply transitive;[exact OLD|eapply transitive;[exact width_syntax|apply syntax_base]]. Defined.
Definition source_entry:derives G (Le (ArithmeticFusedZeroSelection.old O) (entry s)).
Proof. eapply transitive;[exact OLD|eapply transitive;[exact width_visible|apply ArithmeticFusedClosureBinderBudget.input]]. Defined.
Definition source_carrier:derives G (Le (ArithmeticFusedZeroSelection.old O) (carrier s)).
Proof. eapply transitive;[exact source_base|apply base_carrier]. Defined.
Definition normal_carrier:derives G (Le (normal_bound O) (carrier s)).
Proof. eapply transitive;[apply normal_old|exact source_carrier]. Defined.
Definition syntax_carrier:derives G (Le (syntax_bound O) (carrier s)).
Proof. eapply transitive;[apply syntax_old|exact source_carrier]. Defined.
Definition log_floor:derives G (Le (ArithmeticTreeCodes.numeral 5) (log s v)).
Proof. apply ArithmeticJointWorkerIteration.small,B.floor. Defined.
Definition numerical k C t A (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A)):
 derives G (ArithmeticJointWorkerState.state (K s) (base s) (log s v) (normal_bound O) Zero
 (ArithmeticJointWorkerData.logarithm L) (Add C (E.context v))).
Proof.
 apply (ArithmeticJointWorkerRestartState.initial G N (K s) (base s) b H i L C0 (normal_bound O) C (E.context v));
 [apply B.floor|exact NU|field ROOM|apply syntax_base|apply normal_base|apply entry_base| |field (and_right _ _ _ FR)].
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] 1 TY)|].
 eapply transitive;[apply normal_old|eapply transitive;[exact OLD|exact width_worker]].
Defined.
Context (HH:derives G (Le (Succ (Add (Succ i) (normal_bound O))) H)).
Definition local_depth:derives G (Le (normal_bound O) H).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticCallBounds.forget_successor;exact HH]. Defined.
Definition data_reserved:derives G (Le (data O s v)
 (B.data (E.worker s) (E.original_ctx s) (E.original_target s) H)).
Proof. apply ArithmeticJointWorkerRestartReserve.data;exact HH. Defined.
Definition helpers_reserved:derives G (Le (helpers O s v)
 (B.raw (E.origin s) (E.worker s) (E.original_ctx s) (E.original_target s) H)).
Proof. apply ArithmeticJointWorkerRestartReserve.helpers;[apply reflexive|exact HH|exact local_depth]. Defined.
Definition data_carrier:derives G (Le (data O s v) (carrier s)).
Proof. eapply transitive;[exact data_reserved|].
 unfold carrier,V.reentry;apply R.data. Defined.
Definition helpers_carrier:derives G (Le (helpers O s v) (carrier s)).
Proof.
 eapply transitive;[exact helpers_reserved|].
 unfold carrier,V.reentry;apply R.helpers.
Defined.
End Physical.
Section Atomic.
Context (G:list formula) (O:parameters) (s:E.setup) (v:E.frame)
 (BM:derives G (Le (normal_bound O) (E.bound s)))
 (ROOM:derives G (ArithmeticFusedRankOneReplaySyntax.room (E.physical s) (K s) (E.bound s))).
Definition reserve:derives G (ArithmeticFusedZeroReentry.reserve (K s) (raw O s)).
Proof. exact (ArithmeticFusedClosureBinderBudget.reserve G (E.physical s) (K s) (E.bound s) (normal_bound O) BM ROOM). Defined.
Definition raw_origin:derives G (Le (normal_bound O) (raw O s)).
Proof. eapply transitive;[exact BM|eapply transitive;[apply ArithmeticFusedClosureBinderBudget.input|]].
 unfold raw,ArithmeticFusedZeroBinderBudget.data;eapply transitive;apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition width_carrier:derives G (Le (width O s) (carrier s)).
Proof. eapply transitive;[eapply and_left;exact reserve|eapply transitive;[apply syntax_base|apply base_carrier]]. Defined.
Definition allowance_worker:derives G (Le (ArithmeticFusedAtomicAppendBudget.budget (E.bound s)) (worker_bound (K s))).
Proof. eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_size|].
 eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.raw_price|field ROOM]. Defined.
Definition profile k E (BK:derives G (Le k (E.bound s))) (BN:derives G (Le (E.depth v) (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureBudget.stored (ArithmeticFusedRankOneReplaySyntax.sibling (E.bound s)) k E)):
 derives G (ArithmeticFusedZeroBinderBudget.profile (entry s) Zero (E.depth v) k E).
Proof. exact (ArithmeticFusedClosureBinderBudget.profile G (E.bound s) k (E.depth v) E BK BN HE). Defined.
End Atomic.
End ArithmeticFusedCapturedNumerics.
Print Assumptions ArithmeticFusedCapturedNumerics.numerical.
Print Assumptions ArithmeticFusedCapturedNumerics.helpers_carrier.
Print Assumptions ArithmeticFusedCapturedNumerics.width_carrier.
Print Assumptions ArithmeticFusedCapturedNumerics.elapsed.
