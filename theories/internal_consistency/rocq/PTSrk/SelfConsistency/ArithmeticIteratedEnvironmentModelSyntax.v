(** Bounded witnesses for all finite models of the uniform iterated-lift construction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelActions.
Module ArithmeticIteratedEnvironmentModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds.ArithmeticIteratedEnvironmentBounds ArithmeticIteratedEnvironmentModelActions.ArithmeticIteratedEnvironmentModelActions.

Definition point B W R T A O S U M F V I:=conditions (instance B W R T A O S U M F V I).
Definition package B W R T:=exists_block 8 (capacity (Succ (target_limit B W)))
 (point (up 8 B) (up 8 W) (up 8 R) (up 8 T) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded B W R T A O S U M F V I : bounded (point B W R T A O S U M F V I).
Proof. apply conditions_bounded. Qed.
Lemma package_bounded B W R T : bounded (package B W R T).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename B W R T A O S U M F V I f : rename_formula f (point B W R T A O S U M F V I)=
 point (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T) (rename_term f A) (rename_term f O)
 (rename_term f S) (rename_term f U) (rename_term f M) (rename_term f F) (rename_term f V) (rename_term f I).
Proof. unfold point;rewrite conditions_rename,instance_rename;reflexivity. Qed.
Lemma point_subst B W R T A O S U M F V I f : subst_formula f (point B W R T A O S U M F V I)=
 point (subst_term f B) (subst_term f W) (subst_term f R) (subst_term f T) (subst_term f A) (subst_term f O)
 (subst_term f S) (subst_term f U) (subst_term f M) (subst_term f F) (subst_term f V) (subst_term f I).
Proof. unfold point;rewrite conditions_subst,instance_subst;reflexivity. Qed.
Lemma package_rename B W R T f : rename_formula f (package B W R T)=package (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T).
Proof. unfold package;rewrite block_rename,point_rename;cbn [capacity rename_term];rewrite target_limit_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma package_subst B W R T f : subst_formula f (package B W R T)=package (subst_term f B) (subst_term f W) (subst_term f R) (subst_term f T).
Proof. unfold package;rewrite block_subst,point_subst;cbn [capacity subst_term];rewrite target_limit_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition introduce G B W R T A O S U M F V I
 (BA:derives G (Le A (capacity (Succ (target_limit B W)))))
 (BO:derives G (Le O (capacity (Succ (target_limit B W)))))
 (BS:derives G (Le S (capacity (Succ (target_limit B W)))))
 (BU:derives G (Le U (capacity (Succ (target_limit B W)))))
 (BM:derives G (Le M (capacity (Succ (target_limit B W)))))
 (BF:derives G (Le F (capacity (Succ (target_limit B W)))))
 (BV:derives G (Le V (capacity (Succ (target_limit B W)))))
 (BI:derives G (Le I (capacity (Succ (target_limit B W)))))
 (HP:derives G (point B W R T A O S U M F V I)) : derives G (package B W R T).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 8 _ _
 (fun z=>match z with 0=>I|1=>V|2=>F|3=>M|4=>U|5=>S|6=>O|_=>A end)).
 - intros [|[|[|[|[|[|[|[|z]]]]]]]] Hz;try lia;assumption.
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;exact HP.
Defined.

End ArithmeticIteratedEnvironmentModelSyntax.
Print Assumptions ArithmeticIteratedEnvironmentModelSyntax.package_bounded.
Print Assumptions ArithmeticIteratedEnvironmentModelSyntax.introduce.
