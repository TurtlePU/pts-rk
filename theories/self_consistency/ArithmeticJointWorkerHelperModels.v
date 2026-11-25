(** Construct the four actual next-step worker models. Their numeric carriers
    use the separate additive helper reserve, never the typing helper output. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticFiniteSetActions ArithmeticPositiveModelTelescope
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticEnvironmentInvariantProgram
 ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions
 ArithmeticTypedModelSyntax ArithmeticJointWorkerHelpers ArithmeticTypingOffsetTableBounds.
Module ArithmeticJointWorkerHelperModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope
 ArithmeticJointWorkerHelpers.ArithmeticJointWorkerHelpers.
Lemma syntax_rename Q L U f : rename_term f (syntax Q L U)=syntax
 (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f L) (rename_term f U).
Proof. unfold syntax;cbn [rename_term];rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_rename,ArithmeticTypedModelSyntax.syntax_limit_rename;reflexivity. Qed.
Lemma normal_rename Q U f : rename_term f (normal Q U)=normal
 (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f U).
Proof. unfold normal;cbn [rename_term];rewrite ArithmeticTypedModelSyntax.normal_limit_rename;reflexivity. Qed.
Lemma entry_rename Q U f : rename_term f (entry Q U)=entry
 (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f U).
Proof. unfold entry;cbn [rename_term];rewrite ArithmeticTypedModelSyntax.entry_limit_rename;reflexivity. Qed.
Definition model_limit Q L U:=Add (syntax Q L U) (Add (normal Q U) (Add U (entry Q U))).
Definition storage Q L U:=capacity (Succ (model_limit Q L U)).
Definition requests Q L U:=[
 original (syntax Q L U);
 relative ArithmeticNormalizedProgram.program (up 1 (normal Q U)) (Var 0) (Succ (up 1 (syntax Q L U)));
 relative ArithmeticHereditaryProgram.program (up 2 U) (Var 1) (Succ (up 2 (syntax Q L U)));
 relative (ArithmeticEnvironmentInvariantProgram.program ArithmeticCheckerProgram.Lookup)
  (up 3 (entry Q U)) (Var 1) (Succ (up 3 (normal Q U)))].
Definition tables Q L U:=certificates (requests Q L U).
Definition frame_instance Q L U:=instance (ArithmeticHereditaryNormalSetup.up_parameters 4 Q)
 (up 4 L) (up 4 U) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma conjunction_rename f A B : rename_formula f (And A B)=And (rename_formula f A) (rename_formula f B). Proof. reflexivity. Qed.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_request H:=
 cbn [List.length] in H;unfold shift_term,up in H;
 repeat first [rewrite ArithmeticEquality.rename_term_comp in H|rewrite successor_rename in H|
 rewrite syntax_rename in H|rewrite normal_rename in H|rewrite entry_rename in H|progress cbn [rename_term] in H].
Definition conditions_from_tables G Q L U (HT:derives G (tables Q L U)) :
 derives G (ArithmeticHereditaryNormalSetup.conditions (frame_instance Q L U)).
Proof.
 unfold frame_instance;apply ready.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite original_certificate,ArithmeticCheckerFacts.model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_right in H.
   rewrite relative_certificate,relative_model_rename in H.
   normalize_request H;exact H.
Defined.
Definition table_bound G Q L U j (HJ:j<4) (HT:derives G (tables Q L U)) :
 derives G (Le (Var (3-j)) (storage (ArithmeticHereditaryNormalSetup.up_parameters 4 Q) (up 4 L) (up 4 U))).
Proof.
 destruct j as [|[|[|[|j]]]];try lia.
 - pose proof HT as H;unfold tables,requests in H;apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 3) (rename_term (fun i=>3+S i) (capacity (Succ (syntax Q L U)))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticTypingOffsetTableBounds.capacity_monotone].
   unfold model_limit;ArithmeticBoundedWorkerLimits.sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 1 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 2) (rename_term (fun i=>2+S i) (capacity (Succ (up 1 (normal Q U))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticTypingOffsetTableBounds.capacity_monotone].
   unfold model_limit;ArithmeticBoundedWorkerLimits.sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 2 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 1) (rename_term (fun i=>1+S i) (capacity (Succ (up 2 (U))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticTypingOffsetTableBounds.capacity_monotone].
   unfold model_limit;ArithmeticBoundedWorkerLimits.sum_cover.
 - pose proof HT as H;unfold tables,requests in H;do 3 (apply and_right in H);apply and_left in H.
   unfold raise in H;rewrite conjunction_rename in H;apply and_left in H.
   rewrite order_rename in H;unfold shift_term in H;rewrite ArithmeticEquality.rename_term_comp in H.
   change (derives G (Le (Var 0) (rename_term (fun i=>0+S i) (capacity (Succ (up 3 (entry Q U))))))) in H.
   rewrite capacity_rename in H;normalize_request H.
   eapply transitive;[exact H|apply ArithmeticTypingOffsetTableBounds.capacity_monotone].
   unfold model_limit;ArithmeticBoundedWorkerLimits.sum_cover.
Defined.
Definition construct G Q L U : derives G (telescope (requests Q L U)).
Proof. apply ArithmeticPositiveModelTelescope.construct. Defined.
Definition with_models G Q L U A
 (H:derives (ArithmeticHereditaryNormalSetup.conditions (frame_instance Q L U)::
 ArithmeticPositiveModelTelescope.context (requests Q L U) G) (raise 4 A)) : derives G A.
Proof.
 eapply (ArithmeticPositiveModelTelescope.use_certificates G (requests Q L U) A).
 eapply imp_elim;[apply under;exact (imp_intro _ _ _ H)|].
 apply conditions_from_tables;apply here.
Defined.
End ArithmeticJointWorkerHelperModels.
Print Assumptions ArithmeticJointWorkerHelperModels.conditions_from_tables.
Print Assumptions ArithmeticJointWorkerHelperModels.table_bound.
Print Assumptions ArithmeticJointWorkerHelperModels.construct.
Print Assumptions ArithmeticJointWorkerHelperModels.with_models.
