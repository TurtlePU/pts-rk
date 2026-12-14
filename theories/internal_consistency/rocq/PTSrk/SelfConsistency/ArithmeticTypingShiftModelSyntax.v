(** All nine auxiliary typing-transport tables are bounded witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticTypingShiftSetup ArithmeticTypingShiftModelActions ArithmeticTypingShiftModelLimits.
Module ArithmeticTypingShiftModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup ArithmeticTypingShiftModelActions.ArithmeticTypingShiftModelActions ArithmeticTypingShiftModelLimits.ArithmeticTypingShiftModelLimits.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma capacity_subst f t : subst_term f (capacity t)=capacity (subst_term f t). Proof. reflexivity. Qed.
Definition point B R T S P L H C O A F I:=conditions (instance B R T S P L H C O A F I).
Definition package B R T:=exists_block 9 (capacity (Succ (model_limit B))) (point (up 9 B) (up 9 R) (up 9 T) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded B R T S P L H C O A F I : bounded (point B R T S P L H C O A F I).
Proof. apply conditions_bounded. Qed.
Lemma package_bounded B R T : bounded (package B R T).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B R T S P L H C O A F I f : rename_formula f (point B R T S P L H C O A F I)=point (rename_term f B) (rename_term f R) (rename_term f T) (rename_term f S) (rename_term f P) (rename_term f L) (rename_term f H) (rename_term f C) (rename_term f O) (rename_term f A) (rename_term f F) (rename_term f I).
Proof. unfold point;rewrite conditions_rename,instance_rename;reflexivity. Qed.
Lemma package_rename B R T f : rename_formula f (package B R T)=package (rename_term f B) (rename_term f R) (rename_term f T).
Proof. unfold package;rewrite block_rename,point_rename;rewrite capacity_rename;cbn [rename_term];rewrite model_limit_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst B R T S P L H C O A F I f : subst_formula f (point B R T S P L H C O A F I)=point (subst_term f B) (subst_term f R) (subst_term f T) (subst_term f S) (subst_term f P) (subst_term f L) (subst_term f H) (subst_term f C) (subst_term f O) (subst_term f A) (subst_term f F) (subst_term f I).
Proof. unfold point;rewrite conditions_subst,instance_subst;reflexivity. Qed.
Lemma package_subst B R T f : subst_formula f (package B R T)=package (subst_term f B) (subst_term f R) (subst_term f T).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst;rewrite capacity_subst;cbn [subst_term];rewrite model_limit_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B R T S P L H C O A F I
 (BS:derives G (Le S (capacity (Succ (model_limit B)))))
 (BP:derives G (Le P (capacity (Succ (model_limit B)))))
 (BL:derives G (Le L (capacity (Succ (model_limit B)))))
 (BH:derives G (Le H (capacity (Succ (model_limit B)))))
 (BC:derives G (Le C (capacity (Succ (model_limit B)))))
 (BO:derives G (Le O (capacity (Succ (model_limit B)))))
 (BA:derives G (Le A (capacity (Succ (model_limit B)))))
 (BF:derives G (Le F (capacity (Succ (model_limit B)))))
 (BI:derives G (Le I (capacity (Succ (model_limit B)))))
 (HP:derives G (point B R T S P L H C O A F I)) : derives G (package B R T).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 9 _ _ (fun z=>match z with 0=>I|1=>F|2=>A|3=>O|4=>C|5=>H|6=>L|7=>P|_=>S end)).
 - intros [|[|[|[|[|[|[|[|[|z]]]]]]]]] Hz;try lia;assumption.
 - rewrite point_subst,!assign_up;cbn [subst_term];exact HP.
Defined.
End ArithmeticTypingShiftModelSyntax.
Print Assumptions ArithmeticTypingShiftModelSyntax.introduce.
