(** Construct the three auxiliary tables internally and use their actual
    witnesses to standardize original readback. Neither auxiliary totality nor
    a count/output bound is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticExponentLaws ArithmeticMultiplicationOrder ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticFiniteSetActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedBlockMapping
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackCostProgram
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput
 ArithmeticReadbackStandardSyntax ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandard.
Module ArithmeticReadbackStandardModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters
 ArithmeticReadbackStandardSetup.ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput.ArithmeticReadbackStandardOutput
 ArithmeticReadbackStandardSyntax.ArithmeticReadbackStandardSyntax ArithmeticReadbackStandardModelSyntax.ArithmeticReadbackStandardModelSyntax.
Lemma capacity_rename f t : rename_term f (capacity t)=capacity (rename_term f t). Proof. reflexivity. Qed.
Lemma successor_rename f t : rename_term f (Succ t)=Succ (rename_term f t). Proof. reflexivity. Qed.
Ltac normalize_limits X := rewrite ?capacity_rename,?successor_rename,?query_limit_rename,?count_limit_rename in X.
Definition after_3 G P H S K
 (MH:derives G (ArithmeticHeadPathProgram.model (query_limit P) (source_table P) (Succ (source_bound P)) H))
 (BH:derives G (Le H (capacity (Succ (query_limit P)))))
 (MS:derives G (ArithmeticStandardProgram.model (query_limit P) H (Succ (query_limit P)) S))
 (BS:derives G (Le S (capacity (Succ (query_limit P)))))
 (MK:derives G (ArithmeticReadbackCostProgram.model (count_limit P) (base_table P) (base_width P) K))
 (BK:derives G (Le K (capacity (Succ (count_limit P)))))
 : derives G (models P).
Proof.
 eapply (introduce G P H S K).
 - unfold storage;eapply transitive;[exact BH|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;apply extend_right].
 - unfold storage;eapply transitive;[exact BS|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;apply extend_right].
 - unfold storage;eapply transitive;[exact BK|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone;apply ArithmeticDigitBounds.extend_left].
 - apply and_intro;[exact MH|apply and_intro;[exact MS|apply and_intro;[exact MK|apply eq_reflexivity]]].
Defined.
Definition after_2 G P H S
 (MH:derives G (ArithmeticHeadPathProgram.model (query_limit P) (source_table P) (Succ (source_bound P)) H))
 (BH:derives G (Le H (capacity (Succ (query_limit P)))))
 (MS:derives G (ArithmeticStandardProgram.model (query_limit P) H (Succ (query_limit P)) S))
 (BS:derives G (Le S (capacity (Succ (query_limit P)))))
 : derives G (models P).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;normalize_limits PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite ArithmeticStandardProgram.model_rename in PMS;normalize_limits PMS;cbn [rename_term] in PMS.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;normalize_limits PBS;cbn [rename_term] in PBS.
 pose proof (ArithmeticReadbackCostProgram.exists_model G (count_limit P) (base_table P) (base_width P)) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite models_rename.
 eapply (after_3 _ (rename_parameters Datatypes.S P) (shift_term H) (shift_term S) (Var 0));[relax PMH|relax PBH|relax PMS|relax PBS|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_1 G P H
 (MH:derives G (ArithmeticHeadPathProgram.model (query_limit P) (source_table P) (Succ (source_bound P)) H))
 (BH:derives G (Le H (capacity (Succ (query_limit P)))))
 : derives G (models P).
Proof.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticHeadPathProgram.model_rename in PMH;normalize_limits PMH;cbn [rename_term] in PMH.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;normalize_limits PBH;cbn [rename_term] in PBH.
 pose proof (ArithmeticStandardProgram.exists_model G (query_limit P) H (Succ (query_limit P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite models_rename.
 eapply (after_2 _ (rename_parameters Datatypes.S P) (shift_term H) (Var 0));[relax PMH|relax PBH|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition after_0 G P
 : derives G (models P).
Proof.
 pose proof (ArithmeticHeadPathProgram.exists_model G (query_limit P) (source_table P) (Succ (source_bound P))) as HE;unfold BEx,shift_term in HE;normalize_limits HE;cbn [rename_term] in HE.
 eapply ex_elim;[exact HE|].
 unfold shift_formula;rewrite models_rename.
 eapply (after_1 _ (rename_parameters Datatypes.S P) (Var 0));[eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition construct_models G P : derives G (models P).
Proof. apply after_0. Defined.
Definition matrix P normal n t d u H S K:=And (point P H S K)
 (result (instance P H S K) normal n t d u).
Definition package P normal n t d u:=exists_block 3 (storage P)
 (matrix (up_parameters 3 P) normal (up 3 n) (up 3 t) (up 3 d) (up 3 u) (Var 2) (Var 1) (Var 0)).
Lemma matrix_bounded P normal n t d u H S K : bounded (matrix P normal n t d u H S K).
Proof. apply bounded_and;[apply point_bounded|apply result_bounded]. Qed.
Lemma package_bounded P normal n t d u : bounded (package P normal n t d u).
Proof. apply exists_bounded,matrix_bounded. Qed.
Lemma matrix_rename P normal n t d u H S K f : rename_formula f (matrix P normal n t d u H S K)=
 matrix (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u)
 (rename_term f H) (rename_term f S) (rename_term f K).
Proof. unfold matrix;cbn [rename_formula];rewrite point_rename,result_rename,instance_rename;reflexivity. Qed.
Lemma package_rename P normal n t d u f : rename_formula f (package P normal n t d u)=
 package (rename_parameters f P) normal (rename_term f n) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,matrix_rename,storage_rename,up_parameters_rename,!up_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma matrix_subst P normal n t d u H S K f : subst_formula f (matrix P normal n t d u H S K)=
 matrix (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u)
 (subst_term f H) (subst_term f S) (subst_term f K).
Proof. unfold matrix;cbn [subst_formula];rewrite point_subst,result_subst,instance_subst;reflexivity. Qed.
Lemma package_subst P normal n t d u f : subst_formula f (package P normal n t d u)=
 package (subst_parameters f P) normal (subst_term f n) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,matrix_subst,storage_subst,up_parameters_subst,!lifted_up;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition construct G P normal n t d u (MT:derives G (source_model_f P))
 (HF:derives G (readback P normal n t d u)) : derives G (package P normal n t d u).
Proof.
 pose proof (push 3 (storage P) G _ MT) as PM;unfold raise in PM;rewrite source_model_rename in PM.
 pose proof (push 3 (storage P) G _ HF) as PF;unfold raise in PF;rewrite readback_rename in PF.
 unfold package;eapply ArithmeticBoundedBlockMapping.map_block;[|apply construct_models].
 apply and_intro;[apply here|].
 eapply ArithmeticReadbackStandard.construct;[eapply ready;[relax PM|apply here]|relax PF].
Defined.
End ArithmeticReadbackStandardModels.
Print Assumptions ArithmeticReadbackStandardModels.construct_models.
Print Assumptions ArithmeticReadbackStandardModels.construct.
