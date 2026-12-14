(** Bounded witnesses for every model in the constructive worker induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionModelActions ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionLimitActions.
Module ArithmeticWorkerConstructionModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticWitnessAssignments.ArithmeticWitnessAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionModelActions.ArithmeticWorkerConstructionModelActions ArithmeticWorkerConstructionLimits.ArithmeticWorkerConstructionLimits ArithmeticWorkerConstructionLimitActions.ArithmeticWorkerConstructionLimitActions.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma capacity_subst f t : subst_term f (capacity t)=capacity (subst_term f t). Proof. reflexivity. Qed.
Definition point Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2:=conditions (instance Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2).
Definition package Q:=exists_block 19 (capacity (Succ (model_limit Q))) (point (ArithmeticHereditaryNormalSetup.up_parameters 19 Q) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2 : bounded (point Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2).
Proof. apply conditions_bounded. Qed.
Lemma package_bounded Q : bounded (package Q).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2 f : rename_formula f (point Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2)=point (ArithmeticHereditaryNormalSetup.rename_parameters f Q) (rename_term f R0) (rename_term f R1) (rename_term f H1) (rename_term f A1) (rename_term f T1) (rename_term f A) (rename_term f O) (rename_term f S) (rename_term f U) (rename_term f M) (rename_term f F) (rename_term f V) (rename_term f I) (rename_term f R2) (rename_term f T2) (rename_term f S2) (rename_term f M2) (rename_term f U2) (rename_term f V2).
Proof. unfold point;rewrite conditions_rename,instance_rename;reflexivity. Qed.
Lemma package_rename Q f : rename_formula f (package Q)=package (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold package;rewrite block_rename,point_rename;rewrite capacity_rename,successor_rename,model_limit_rename,ArithmeticHereditaryNormalSetup.up_parameters_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2 f : subst_formula f (point Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2)=point (ArithmeticHereditaryNormalSetup.subst_parameters f Q) (subst_term f R0) (subst_term f R1) (subst_term f H1) (subst_term f A1) (subst_term f T1) (subst_term f A) (subst_term f O) (subst_term f S) (subst_term f U) (subst_term f M) (subst_term f F) (subst_term f V) (subst_term f I) (subst_term f R2) (subst_term f T2) (subst_term f S2) (subst_term f M2) (subst_term f U2) (subst_term f V2).
Proof. unfold point;rewrite conditions_subst,instance_subst;reflexivity. Qed.
Lemma package_subst Q f : subst_formula f (package Q)=package (ArithmeticHereditaryNormalSetup.subst_parameters f Q).
Proof. unfold package;rewrite block_subst,point_subst;rewrite capacity_subst,successor_subst,model_limit_subst,ArithmeticHereditaryNormalSetup.up_parameters_subst;cbn [subst_term ArithmeticGroundHornSyntax.lifts lift_subst];reflexivity. Qed.
Definition introduce G Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2
 (BR0:derives G (Le R0 (capacity (Succ (model_limit Q)))))
 (BR1:derives G (Le R1 (capacity (Succ (model_limit Q)))))
 (BH1:derives G (Le H1 (capacity (Succ (model_limit Q)))))
 (BA1:derives G (Le A1 (capacity (Succ (model_limit Q)))))
 (BT1:derives G (Le T1 (capacity (Succ (model_limit Q)))))
 (BA:derives G (Le A (capacity (Succ (model_limit Q)))))
 (BO:derives G (Le O (capacity (Succ (model_limit Q)))))
 (BS:derives G (Le S (capacity (Succ (model_limit Q)))))
 (BU:derives G (Le U (capacity (Succ (model_limit Q)))))
 (BM:derives G (Le M (capacity (Succ (model_limit Q)))))
 (BF:derives G (Le F (capacity (Succ (model_limit Q)))))
 (BV:derives G (Le V (capacity (Succ (model_limit Q)))))
 (BI:derives G (Le I (capacity (Succ (model_limit Q)))))
 (BR2:derives G (Le R2 (capacity (Succ (model_limit Q)))))
 (BT2:derives G (Le T2 (capacity (Succ (model_limit Q)))))
 (BS2:derives G (Le S2 (capacity (Succ (model_limit Q)))))
 (BM2:derives G (Le M2 (capacity (Succ (model_limit Q)))))
 (BU2:derives G (Le U2 (capacity (Succ (model_limit Q)))))
 (BV2:derives G (Le V2 (capacity (Succ (model_limit Q)))))
 (HP:derives G (point Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2)) : derives G (package Q).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 19 _ _ (fun z=>match z with 0=>V2|1=>U2|2=>M2|3=>S2|4=>T2|5=>R2|6=>I|7=>V|8=>F|9=>M|10=>U|11=>S|12=>O|13=>A|14=>T1|15=>A1|16=>H1|17=>R1|_=>R0 end)).
 - intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|z]]]]]]]]]]]]]]]]]]] Hz;try lia;assumption.
 - rewrite point_subst,ArithmeticHereditaryNormalSetup.parameters_assign;cbn [subst_term];exact HP.
Defined.
End ArithmeticWorkerConstructionModelSyntax.
Print Assumptions ArithmeticWorkerConstructionModelSyntax.introduce.
