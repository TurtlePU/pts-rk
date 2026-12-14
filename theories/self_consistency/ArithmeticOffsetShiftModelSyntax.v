(** Bounded finite original/offset models with uniform construction for all
    source codes, context lengths, cutoffs and offsets within the source bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticFiniteSetActions ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticHornModelSubstitution ArithmeticOffsetShiftTotalitySyntax ArithmeticUniversalBlocks.
Module ArithmeticOffsetShiftModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution.
Definition uniform B S W T:=alls 2 B (ArithmeticOffsetShiftTotalitySyntax.at_code
 (up 2 B) (up 2 S) (up 2 W) (up 2 T) (Var 1) (Var 0)).
Lemma uniform_bounded B S W T : bounded (uniform B S W T).
Proof. apply alls_bounded,ArithmeticOffsetShiftTotalitySyntax.at_bounded. Qed.
Lemma uniform_rename B S W T f : rename_formula f (uniform B S W T)=
 uniform (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f T).
Proof. unfold uniform;rewrite all_block_rename,ArithmeticOffsetShiftTotalitySyntax.at_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma uniform_subst B S W T f : subst_formula f (uniform B S W T)=
 uniform (subst_term f B) (subst_term f S) (subst_term f W) (subst_term f T).
Proof. unfold uniform;rewrite ArithmeticUniversalBlocks.block_subst,ArithmeticOffsetShiftTotalitySyntax.at_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition point B S W R T:=And (ArithmeticCheckerFacts.model W R (Succ W))
 (And (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)) (uniform B S W T)).
Definition package B S W:=exists_block 2 (capacity (Succ W))
 (point (up 2 B) (up 2 S) (up 2 W) (Var 1) (Var 0)).
Lemma point_bounded B S W R T : bounded (point B S W R T).
Proof. apply bounded_and;[apply original_model_bounded|apply bounded_and;[apply ArithmeticOffsetShiftProgram.model_bounded|apply uniform_bounded]]. Qed.
Lemma package_bounded B S W : bounded (package B S W).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B S W R T f : rename_formula f (point B S W R T)=
 point (rename_term f B) (rename_term f S) (rename_term f W) (rename_term f R) (rename_term f T).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticOffsetShiftProgram.model_rename,uniform_rename;reflexivity. Qed.
Lemma point_subst B S W R T f : subst_formula f (point B S W R T)=
 point (subst_term f B) (subst_term f S) (subst_term f W) (subst_term f R) (subst_term f T).
Proof. unfold point;cbn [subst_formula];rewrite original_model_subst,ArithmeticOffsetShiftProgram.model_subst,uniform_subst;reflexivity. Qed.
Lemma package_rename B S W f : rename_formula f (package B S W)=package (rename_term f B) (rename_term f S) (rename_term f W).
Proof. unfold package;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B S W f : subst_formula f (package B S W)=package (subst_term f B) (subst_term f S) (subst_term f W).
Proof. unfold package;rewrite block_subst,point_subst;cbn [subst_term];rewrite !lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B S W R T (BR:derives G (Le R (capacity (Succ W)))) (BT:derives G (Le T (capacity (Succ W))))
 (HP:derives G (point B S W R T)) : derives G (package B S W).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>T|_=>R end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;exact HP.
Defined.
End ArithmeticOffsetShiftModelSyntax.
Print Assumptions ArithmeticOffsetShiftModelSyntax.package_bounded.
Print Assumptions ArithmeticOffsetShiftModelSyntax.introduce.
