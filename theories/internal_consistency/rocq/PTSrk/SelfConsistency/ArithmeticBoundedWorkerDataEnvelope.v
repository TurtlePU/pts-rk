(** Recursive worker data has a single exponential bound with a fixed
    polynomial logarithm. Larger helper-model carriers do not occur here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticPairSquaring ArithmeticPolynomialShiftEnvelope ArithmeticPolynomialEnvironmentResources ArithmeticPolynomialEnvironmentBounds ArithmeticFixedPolynomialEnvironmentShift ArithmeticScopePolynomialRecovery ArithmeticPolynomialWorkerScope ArithmeticWorkerRootBounds ArithmeticSingleEnvironmentBounds ArithmeticBetaRootResources ArithmeticSourceDepthExport ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticFormulaActions ArithmeticHereditaryNormalSetup ArithmeticQuantifierBlocks.
Module ArithmeticBoundedWorkerDataEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBoundedWorkerLimits.ArithmeticBoundedWorkerLimits.
Definition scope G Q L (HL:derives G (Le (numeral 5) L)) (HC:derives G (envelope L (source_size Q))) :
 derives G (envelope (level 7 L) (scope_limit Q)).
Proof.
 pose proof (call_envelope G L Scope [source_size Q;source_size Q] HL (HC,(HC,tt))) as HS.
 unfold scope_limit,ArithmeticPolynomialWorkerScope.capacity,ArithmeticScopePolynomialRecovery.capacity.
 apply ArithmeticPolynomialShiftEnvelope.sum.
 - eapply enlarge;[apply (level_increases 3)|exact HS].
 - apply (call_envelope G (level 3 L) Natural [invoke Scope [source_size Q;source_size Q];invoke Scope [source_size Q;source_size Q]]);[eapply transitive;[exact HL|apply level_increases]|exact (HS,(HS,tt))].
Defined.
Definition source_worker G Q L (HL:derives G (Le (numeral 5) L)) (HC:derives G (envelope L (source_size Q))) :
 derives G (envelope (level 10 L) (ArithmeticWorkerRootBounds.source_worker (source_size Q))).
Proof.
 unfold ArithmeticWorkerRootBounds.source_worker,ArithmeticFixedPolynomialEnvironmentShift.worker_capacity.
 change (derives G (envelope (level 6 (level 4 L)) (ArithmeticPolynomialEnvironmentBounds.worker (ArithmeticFixedPolynomialEnvironmentShift.seed (source_size Q) (source_size Q) (source_size Q))))).
 apply ArithmeticPolynomialEnvironmentResources.worker;[eapply transitive;[exact HL|apply level_increases]|].
 apply ArithmeticPolynomialEnvironmentResources.seed;assumption.
Defined.
Definition source_scope G Q L (HL:derives G (Le (numeral 5) L)) (HC:derives G (envelope L (source_size Q))) :
 derives G (envelope (level 5 L) (ArithmeticWorkerRootBounds.scope_head (source_size Q))).
Proof.
 unfold ArithmeticWorkerRootBounds.scope_head,query.
 change (derives G (envelope (level 4 (next L)) (invoke (slot EnvScope) [Succ (source_size Q);Succ (source_size Q);source_size Q]))).
 apply (call_envelope G (next L) (slot EnvScope) [Succ (source_size Q);Succ (source_size Q);source_size Q]);[eapply transitive;[exact HL|apply next_increases]|].
 split;[apply ArithmeticPolynomialShiftEnvelope.successor;exact HC|].
 split;[apply ArithmeticPolynomialShiftEnvelope.successor;exact HC|].
 split;[eapply enlarge;[apply next_increases|exact HC]|exact tt].
Defined.
Definition lift_log L:=Succ (ArithmeticBetaRootResources.pad (level 4 (ArithmeticSourceDepthExport.budget (root_exponent L) L))).
Definition beta_log L:=level 9 (ArithmeticBetaRootResources.exponent (next L) L).
Definition initial_log L:=Succ (ArithmeticBetaRootResources.pad (level 4 (root_exponent L))).
Definition common_log L:=Add (numeral 5) (Add (level 10 L) (Add (lift_log L) (Add (beta_log L) (initial_log L)))).
Definition logarithm L:=level 6 (common_log L).
Lemma lift_log_rename L f : rename_term f (lift_log L)=lift_log (rename_term f L).
Proof. unfold lift_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_rename|rewrite ArithmeticBoundedWorkerLimitActions.successor_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite ArithmeticSourceDepthExport.budget_rename|rewrite ArithmeticBoundedWorkerLimitActions.root_exponent_rename];reflexivity. Qed.
Lemma beta_log_rename L f : rename_term f (beta_log L)=beta_log (rename_term f L).
Proof. unfold beta_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_rename|rewrite ArithmeticBoundedWorkerLimitActions.successor_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite ArithmeticBetaRootResources.exponent_rename];reflexivity. Qed.
Lemma initial_log_rename L f : rename_term f (initial_log L)=initial_log (rename_term f L).
Proof. unfold initial_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_rename|rewrite ArithmeticBoundedWorkerLimitActions.successor_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite ArithmeticBoundedWorkerLimitActions.root_exponent_rename];reflexivity. Qed.
Lemma common_log_rename L f : rename_term f (common_log L)=common_log (rename_term f L).
Proof. unfold common_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_rename|rewrite ArithmeticBoundedWorkerLimitActions.successor_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite lift_log_rename|rewrite beta_log_rename|rewrite initial_log_rename];reflexivity. Qed.
Lemma logarithm_rename L f : rename_term f (logarithm L)=logarithm (rename_term f L).
Proof. unfold logarithm,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_rename|rewrite ArithmeticBoundedWorkerLimitActions.successor_rename|rewrite ArithmeticCallEnvelope.level_rename|rewrite common_log_rename];reflexivity. Qed.
Lemma lift_log_subst L f : subst_term f (lift_log L)=lift_log (subst_term f L).
Proof. unfold lift_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_subst|rewrite ArithmeticBoundedWorkerLimitActions.successor_subst|rewrite ArithmeticCallEnvelope.level_subst|rewrite ArithmeticSourceDepthExport.budget_subst|rewrite ArithmeticBoundedWorkerLimitActions.root_exponent_subst];reflexivity. Qed.
Lemma beta_log_subst L f : subst_term f (beta_log L)=beta_log (subst_term f L).
Proof. unfold beta_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_subst|rewrite ArithmeticBoundedWorkerLimitActions.successor_subst|rewrite ArithmeticCallEnvelope.level_subst|rewrite ArithmeticBetaRootResources.exponent_subst];reflexivity. Qed.
Lemma initial_log_subst L f : subst_term f (initial_log L)=initial_log (subst_term f L).
Proof. unfold initial_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_subst|rewrite ArithmeticBoundedWorkerLimitActions.successor_subst|rewrite ArithmeticCallEnvelope.level_subst|rewrite ArithmeticBoundedWorkerLimitActions.root_exponent_subst];reflexivity. Qed.
Lemma common_log_subst L f : subst_term f (common_log L)=common_log (subst_term f L).
Proof. unfold common_log,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_subst|rewrite ArithmeticBoundedWorkerLimitActions.successor_subst|rewrite ArithmeticCallEnvelope.level_subst|rewrite lift_log_subst|rewrite beta_log_subst|rewrite initial_log_subst];reflexivity. Qed.
Lemma logarithm_subst L f : subst_term f (logarithm L)=logarithm (subst_term f L).
Proof. unfold logarithm,ArithmeticBetaRootResources.pad;repeat first [rewrite ArithmeticBoundedWorkerLimitActions.plus_subst|rewrite ArithmeticBoundedWorkerLimitActions.successor_subst|rewrite ArithmeticCallEnvelope.level_subst|rewrite common_log_subst];reflexivity. Qed.
Definition envelope_bound G Q L (HL:derives G (Le (numeral 5) L)) (HC:derives G (envelope L (source_size Q))) :
 derives G (envelope (logarithm L) (data_worker Q L)).
Proof.
 assert (H0:derives G (envelope (common_log L) (Succ (Succ (source_size Q))))).
 { eapply enlarge;[|apply ArithmeticPolynomialShiftEnvelope.successor,ArithmeticPolynomialShiftEnvelope.successor;exact HC].
   eapply transitive;[apply (level_increases 8)|unfold common_log;sum_cover]. }
 assert (H1:derives G (envelope (common_log L) (ArithmeticPairSquaring.square (scope_limit Q)))).
 { eapply enlarge;[|apply ArithmeticPolynomialShiftEnvelope.square;exact (scope G Q L HL HC)].
   eapply transitive;[apply (level_increases 2)|unfold common_log;sum_cover]. }
 assert (H2:derives G (envelope (common_log L) (Exp (level 4 (ArithmeticSourceDepthExport.budget (root_exponent L) L))))).
 { eapply enlarge with (e:=lift_log L);[unfold common_log;sum_cover|apply ArithmeticBetaRootResources.exponential_envelope]. }
 assert (H3:derives G (envelope (common_log L) (ArithmeticWorkerRootBounds.source_worker (source_size Q)))).
 { eapply enlarge with (e:=level 10 L);[unfold common_log;sum_cover|exact (source_worker G Q L HL HC)]. }
 assert (H4:derives G (envelope (common_log L) (ArithmeticWorkerRootBounds.scope_head (source_size Q)))).
 { eapply enlarge;[|exact (source_scope G Q L HL HC)].
   eapply transitive;[apply (level_increases 5)|unfold common_log;sum_cover]. }
 assert (H5:derives G (envelope (common_log L) (ArithmeticSingleEnvironmentBounds.limit (root_data Q L)))).
 { eapply enlarge with (e:=beta_log L);[unfold common_log;sum_cover|].
   apply ArithmeticBetaRootResources.worker_envelope,ArithmeticPolynomialShiftEnvelope.square;exact HC. }
 assert (H6:derives G (envelope (common_log L) (Exp (level 4 (root_exponent L))))).
 { eapply enlarge with (e:=initial_log L);[unfold common_log;sum_cover|apply ArithmeticBetaRootResources.exponential_envelope]. }
 unfold logarithm,data_worker.
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 5)|exact H0]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 4)|exact H1]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 3)|exact H2]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 2)|exact H3]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;[eapply enlarge;[apply (level_increases 1)|exact H4]|].
 apply ArithmeticPolynomialShiftEnvelope.sum;assumption.
Defined.
Definition bound G Q L (HL:derives G (Le (numeral 5) L)) (HC:derives G (envelope L (source_size Q))) :
 derives G (Le (data_worker Q L) (Exp (logarithm L))).
Proof. eapply transitive;[apply extend_right|exact (envelope_bound G Q L HL HC)]. Defined.
Definition parameters_at:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1).
Definition sentence:=ArithmeticQuantifierBlocks.alls 9 (Imp (Le (numeral 5) (Var 0))
 (Imp (envelope (Var 0) (source_size parameters_at)) (envelope (logarithm (Var 0)) (data_worker parameters_at (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;do 2 apply imp_intro;apply envelope_bound;[apply under,here|apply here]. Defined.
End ArithmeticBoundedWorkerDataEnvelope.
Print Assumptions ArithmeticBoundedWorkerDataEnvelope.envelope_bound.
Print Assumptions ArithmeticBoundedWorkerDataEnvelope.bound.

Print Assumptions ArithmeticBoundedWorkerDataEnvelope.universal.
