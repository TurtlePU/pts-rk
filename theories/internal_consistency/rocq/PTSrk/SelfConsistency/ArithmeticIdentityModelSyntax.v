(** Finite original/hereditary models and a scoped identity, all bounded by
    explicit arithmetic terms. No model or identity is assumed to exist. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticHereditaryFacts ArithmeticHornModelSubstitution ArithmeticIdentityEnvironmentSyntax.
Module ArithmeticIdentityModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution.
Definition point B R T n:=And (ArithmeticCheckerFacts.ArithmeticCheckerFacts.model B R (Succ B))
  (And (ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.model B R (Succ B) T (Succ B))
    (ArithmeticIdentityEnvironmentSyntax.ArithmeticIdentityEnvironmentSyntax.certificate B T n)).
Definition package B n:=exists_block 2 (capacity (Succ B))
  (point (up 2 B) (Var 1) (Var 0) (up 2 n)).
Lemma point_bounded B R T n : bounded (point B R T n).
Proof. apply bounded_and;[apply original_model_bounded|apply bounded_and;[apply hereditary_model_bounded|apply ArithmeticIdentityEnvironmentSyntax.certificate_bounded]]. Qed.
Lemma package_bounded B n : bounded (package B n).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B R T n f : rename_formula f (point B R T n)=
  point (rename_term f B) (rename_term f R) (rename_term f T) (rename_term f n).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,
  ArithmeticIdentityEnvironmentSyntax.certificate_rename;reflexivity. Qed.
Lemma point_subst B R T n s : subst_formula s (point B R T n)=
  point (subst_term s B) (subst_term s R) (subst_term s T) (subst_term s n).
Proof. unfold point;cbn [subst_formula];rewrite original_model_subst,hereditary_model_subst,
  ArithmeticIdentityEnvironmentSyntax.certificate_subst;reflexivity. Qed.
Lemma package_rename B n f : rename_formula f (package B n)=package (rename_term f B) (rename_term f n).
Proof. unfold package;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B n s : subst_formula s (package B n)=package (subst_term s B) (subst_term s n).
Proof. unfold package;rewrite block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;
  cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B R T n (BR:derives G (Le R (capacity (Succ B)))) (BT:derives G (Le T (capacity (Succ B))))
  (HP:derives G (point B R T n)) : derives G (package B n).
Proof.
  unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>R end)).
  - intros [|[|z]] Hz;try lia;assumption.
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up;exact HP.
Defined.
End ArithmeticIdentityModelSyntax.
Print Assumptions ArithmeticIdentityModelSyntax.package_bounded.
Print Assumptions ArithmeticIdentityModelSyntax.introduce.
