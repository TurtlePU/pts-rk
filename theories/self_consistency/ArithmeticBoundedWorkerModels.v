(** EA constructs all seventeen actual tables and discharges every numerical
    guard from the source normality setup and its logarithmic envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions ArithmeticRelativeModelTelescope ArithmeticIteratedEnvironmentBounds ArithmeticHereditaryNormalSetup ArithmeticPairEnvelope ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerModelSyntax ArithmeticBoundedWorkerModelTelescope.
Module ArithmeticBoundedWorkerModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticRelativeModelTelescope.ArithmeticRelativeModelTelescope ArithmeticBoundedWorkerLimits.ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions.ArithmeticBoundedWorkerLimitActions ArithmeticBoundedWorkerModelSyntax.ArithmeticBoundedWorkerModelSyntax ArithmeticBoundedWorkerModelTelescope.ArithmeticBoundedWorkerModelTelescope.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Definition from_tables G Q L
 (HQ:derives G (raise 17 (ArithmeticHereditaryNormalSetup.conditions Q)))
 (HL:derives G (raise 17 (ArithmeticPairEnvelope.envelope L (source_size Q))))
 (HT:derives G (tables Q L)) : derives G (package (ArithmeticHereditaryNormalSetup.up_parameters 17 Q) (up 17 L)).
Proof.
 eapply introduce.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 4 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 5 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 6 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 7 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 8 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 9 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 10 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 11 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 12 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 13 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 14 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 15 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 16 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold storage,shift_term in H;cbn [carrier] in H;rewrite !capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticIteratedEnvironmentBounds.capacity_monotone];unfold model_limit;sum_cover.
 - exact (conditions_from_tables G Q L HQ HL HT).
Defined.
Definition construct G Q L
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (HL:derives G (ArithmeticPairEnvelope.envelope L (source_size Q))) : derives G (package Q L).
Proof.
 apply (use_certificates G (requests Q L)).
 change (derives (certificates (requests Q L)::context (requests Q L) G) (raise 17 (package Q L))).
 unfold raise;rewrite package_rename.
 apply from_tables.
 - apply under;exact (push (requests Q L) G _ HQ).
 - apply under;exact (push (requests Q L) G _ HL).
 - apply here.
Defined.
Definition parameters_at:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters
 (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1).
Definition sentence:=alls 9 (Imp (ArithmeticHereditaryNormalSetup.conditions parameters_at)
 (Imp (ArithmeticPairEnvelope.envelope (Var 0) (source_size parameters_at)) (package parameters_at (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;repeat apply all_intro;do 2 apply imp_intro;apply construct;[apply under,here|apply here]. Defined.
End ArithmeticBoundedWorkerModels.
Print Assumptions ArithmeticBoundedWorkerModels.from_tables.
Print Assumptions ArithmeticBoundedWorkerModels.construct.

Print Assumptions ArithmeticBoundedWorkerModels.universal.
