(** Worker-model helper carriers grow by addition of a data-only allowance.
    No previous helper bound enters that allowance or the next worker bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticBoundedWorkerLimits ArithmeticBoundedWorkerLimitActions
 ArithmeticTypedModelSyntax ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram
 ArithmeticCheckerProgram ArithmeticTermTowerBounds.
Module ArithmeticJointWorkerHelpers.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition stripped C:=HereditaryNormalParameters Zero Zero C Zero Zero Zero Zero Zero.
Definition allowance C L U:=Add (ArithmeticBoundedWorkerLimits.completion_limit (stripped C) L)
 (Add (ArithmeticTypedModelSyntax.syntax_limit U)
  (Add (ArithmeticTypedModelSyntax.normal_limit U) (ArithmeticTypedModelSyntax.entry_limit U))).
Definition syntax Q L U:=Add (ArithmeticBoundedWorkerLimits.completion_limit Q L) (ArithmeticTypedModelSyntax.syntax_limit U).
Definition normal Q U:=Add (normal_bound Q) (ArithmeticTypedModelSyntax.normal_limit U).
Definition entry Q U:=Add (entry_bound Q) (ArithmeticTypedModelSyntax.entry_limit U).
Definition instance Q L U R N T A:=HereditaryNormalParameters (syntax Q L U) (normal Q U) U (entry Q U) R N T A.
Lemma allowance_subst C L U f : subst_term f (allowance C L U)=
 allowance (subst_term f C) (subst_term f L) (subst_term f U).
Proof. unfold allowance;cbn [subst_term];rewrite ArithmeticBoundedWorkerLimitActions.completion_limit_subst,
 ArithmeticTypedModelSyntax.syntax_limit_subst,ArithmeticTypedModelSyntax.normal_limit_subst,
 ArithmeticTypedModelSyntax.entry_limit_subst;reflexivity. Qed.
Definition completion_growth G Q L : derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit Q L)
 (Add (syntax_bound Q) (ArithmeticBoundedWorkerLimits.completion_limit (stripped (worker_bound Q)) L))).
Proof.
 unfold ArithmeticBoundedWorkerLimits.completion_limit,ArithmeticBoundedWorkerLimits.syntax_limit.
 lazymatch goal with |-derives _ (Le (Add (Add _ ?a) ?b) _) =>
 change (derives G (Le (Add (Add (syntax_bound Q) a) b)
  (Add (syntax_bound Q) (Add (Add Zero a) b)))) end.
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone,extend_left.
Defined.
Definition syntax_growth G Q L U : derives G (Le (syntax Q L U) (Add (syntax_bound Q) (allowance (worker_bound Q) L U))).
Proof.
 unfold syntax,allowance.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,completion_growth|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone,extend_right.
Defined.
Definition normal_growth G Q L U : derives G (Le (normal Q U) (Add (normal_bound Q) (allowance (worker_bound Q) L U))).
Proof. apply ArithmeticAdditionOrder.right_monotone;unfold allowance;ArithmeticBoundedWorkerLimits.sum_cover. Defined.
Definition entry_growth G Q L U : derives G (Le (entry Q U) (Add (entry_bound Q) (allowance (worker_bound Q) L U))).
Proof. apply ArithmeticAdditionOrder.right_monotone;unfold allowance;ArithmeticBoundedWorkerLimits.sum_cover. Defined.
Definition syntax_cover G Q L U : derives G (Le (ArithmeticBoundedWorkerLimits.completion_limit Q L) (syntax Q L U)).
Proof. apply extend_right. Defined.
Definition source_syntax G Q L U : derives G (Le (syntax_bound Q) (syntax Q L U)).
Proof. eapply transitive;[apply ArithmeticBoundedWorkerLimits.syntax_cover_0|].
 eapply transitive;[apply ArithmeticBoundedWorkerLimits.completion_cover_0|apply syntax_cover]. Defined.
Definition source_normal G Q U : derives G (Le (normal_bound Q) (normal Q U)).
Proof. apply extend_right. Defined.
Definition source_entry G Q U : derives G (Le (entry_bound Q) (entry Q U)).
Proof. apply extend_right. Defined.
Definition ready G Q L U R N T A
 (MR:derives G (ArithmeticCheckerFacts.model (syntax Q L U) R (Succ (syntax Q L U))))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal Q U) R (Succ (syntax Q L U)) N (Succ (normal Q U))))
 (MT:derives G (ArithmeticHereditaryFacts.model U R (Succ (syntax Q L U)) T (Succ U)))
 (MA:derives G (ArithmeticEnvironmentInvariantProgram.model ArithmeticCheckerProgram.Lookup (entry Q U) N (Succ (normal Q U)) A (Succ (entry Q U)))) :
 derives G (conditions (instance Q L U R N T A)).
Proof.
 unfold conditions,instance;cbn [syntax_bound normal_bound worker_bound entry_bound syntax_table normal_table worker_table entry_table].
 apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MT|apply and_intro;[exact MA|apply and_intro;[|apply eq_reflexivity]]]]].
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds.
 apply and_intro.
 - eapply transitive;[|apply extend_left].
   unfold ArithmeticTypedModelSyntax.syntax_limit;ArithmeticBoundedWorkerLimits.sum_cover.
 - apply and_intro.
   + eapply transitive;[|apply extend_left].
     unfold ArithmeticTypedModelSyntax.syntax_limit;ArithmeticBoundedWorkerLimits.sum_cover.
   + apply and_intro.
     * eapply transitive;[|apply extend_left];apply extend_left.
     * eapply transitive;[|apply extend_left];apply extend_left.
Defined.
Definition height:=ArithmeticTermTowerBounds.height (allowance (Var 0) (Var 1) (Var 2)).
Definition allowance_bound G C L U X (HC:derives G (Le C X)) (HL:derives G (Le L X))
 (HU:derives G (Le U X)) : derives G (Le (allowance C L U) (ArithmeticTermTowerBounds.iterate height X)).
Proof.
 pose (f:=fun i=>match i with 0=>C|1=>L|_=>U end).
 assert (HF:forall i,derives G (Le (f i) X)) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (allowance (Var 0) (Var 1) (Var 2)) G f X HF) as H.
 rewrite allowance_subst in H;exact H.
Defined.
Definition reserve B H d:=Add B (Mul H d).
Definition reserve_initial G B H : derives G (Le B (reserve B H Zero)).
Proof. apply extend_right. Defined.
Definition reserve_step G B H d x y (HX:derives G (Le x (reserve B H d)))
 (HY:derives G (Le y (Add x H))) : derives G (Le y (reserve B H (Succ d))).
Proof.
 eapply transitive;[exact HY|];unfold reserve in *.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|].
 eapply right_equality;[apply addition_right,symmetry;apply arithmetic,multiplication_successor|].
 eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply reflexive].
Defined.
Definition syntax_reserve G Q L U B H d
 (HX:derives G (Le (syntax_bound Q) (reserve B H d)))
 (HA:derives G (Le (allowance (worker_bound Q) L U) H)) :
 derives G (Le (syntax Q L U) (reserve B H (Succ d))).
Proof. eapply reserve_step;[exact HX|];eapply transitive;[apply syntax_growth|apply ArithmeticAdditionOrder.right_monotone;exact HA]. Defined.
Definition normal_reserve G Q L U B H d
 (HX:derives G (Le (normal_bound Q) (reserve B H d)))
 (HA:derives G (Le (allowance (worker_bound Q) L U) H)) :
 derives G (Le (normal Q U) (reserve B H (Succ d))).
Proof. eapply reserve_step;[exact HX|];eapply transitive;[apply normal_growth|apply ArithmeticAdditionOrder.right_monotone;exact HA]. Defined.
Definition entry_reserve G Q L U B H d
 (HX:derives G (Le (entry_bound Q) (reserve B H d)))
 (HA:derives G (Le (allowance (worker_bound Q) L U) H)) :
 derives G (Le (entry Q U) (reserve B H (Succ d))).
Proof. eapply reserve_step;[exact HX|];eapply transitive;[apply entry_growth|apply ArithmeticAdditionOrder.right_monotone;exact HA]. Defined.
End ArithmeticJointWorkerHelpers.
Print Assumptions ArithmeticJointWorkerHelpers.ready.
Print Assumptions ArithmeticJointWorkerHelpers.allowance_bound.
Print Assumptions ArithmeticJointWorkerHelpers.syntax_reserve.
