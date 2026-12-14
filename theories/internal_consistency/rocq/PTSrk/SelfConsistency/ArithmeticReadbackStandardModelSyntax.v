(** Constructible head, standard and count tables for original readback.
    All three query carriers are polynomial in the original normal carrier. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticFiniteSetActions ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackCostProgram
 ArithmeticStandardBounds ArithmeticReadbackCostOutput ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup.
Module ArithmeticReadbackStandardModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters
 ArithmeticReadbackStandardSetup.ArithmeticReadbackStandardSetup.
Definition query_limit P:=ArithmeticStandardBounds.limit (source_bound P).
Definition count_limit P:=ArithmeticReadbackCostOutput.limit (source_bound P).
Definition storage P:=capacity (Succ (Add (query_limit P) (count_limit P))).
Lemma query_limit_rename P f : rename_term f (query_limit P)=query_limit (rename_parameters f P).
Proof. unfold query_limit;rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma count_limit_rename P f : rename_term f (count_limit P)=count_limit (rename_parameters f P).
Proof. unfold count_limit;rewrite ArithmeticReadbackCostOutput.limit_rename;reflexivity. Qed.
Lemma storage_rename P f : rename_term f (storage P)=storage (rename_parameters f P).
Proof. unfold storage,capacity;cbn [rename_term];rewrite query_limit_rename,count_limit_rename;reflexivity. Qed.
Lemma query_limit_subst P f : subst_term f (query_limit P)=query_limit (subst_parameters f P).
Proof. unfold query_limit;rewrite ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Lemma count_limit_subst P f : subst_term f (count_limit P)=count_limit (subst_parameters f P).
Proof. unfold count_limit;rewrite ArithmeticReadbackCostOutput.limit_subst;reflexivity. Qed.
Lemma storage_subst P f : subst_term f (storage P)=storage (subst_parameters f P).
Proof. unfold storage,capacity;cbn [subst_term];rewrite query_limit_subst,count_limit_subst;reflexivity. Qed.
Definition instance P H S K:=ReadbackStandardParameters (source_bound P) (source_table P) (base_table P) (base_width P)
 (query_limit P) H (query_limit P) S (count_limit P) K.
Definition point P H S K:=And (ArithmeticHeadPathProgram.model (query_limit P) (source_table P) (Succ (source_bound P)) H)
 (And (ArithmeticStandardProgram.model (query_limit P) H (Succ (query_limit P)) S)
 (And (ArithmeticReadbackCostProgram.model (count_limit P) (base_table P) (base_width P) K) (Eq Zero Zero))).
Definition models P:=exists_block 3 (storage P) (point (up_parameters 3 P) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P H S K : bounded (point P H S K).
Proof. apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|apply bounded_and;
 [apply ArithmeticStandardProgram.model_bounded|apply bounded_and;[apply ArithmeticReadbackCostProgram.model_bounded|constructor]]]. Qed.
Lemma models_bounded P : bounded (models P).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma instance_rename P H S K f : rename_parameters f (instance P H S K)=
 instance (rename_parameters f P) (rename_term f H) (rename_term f S) (rename_term f K).
Proof. unfold instance,rename_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table];rewrite query_limit_rename,count_limit_rename;reflexivity. Qed.
Lemma point_rename P H S K f : rename_formula f (point P H S K)=
 point (rename_parameters f P) (rename_term f H) (rename_term f S) (rename_term f K).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,ArithmeticReadbackCostProgram.model_rename;
 cbn [rename_term];rewrite !query_limit_rename,count_limit_rename;reflexivity. Qed.
Lemma models_rename P f : rename_formula f (models P)=models (rename_parameters f P).
Proof. unfold models;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma instance_subst P H S K f : subst_parameters f (instance P H S K)=
 instance (subst_parameters f P) (subst_term f H) (subst_term f S) (subst_term f K).
Proof. unfold instance,subst_parameters,map_parameters;cbn [source_bound source_table base_table base_width path_bound path_table standard_bound standard_table cost_bound cost_table];rewrite query_limit_subst,count_limit_subst;reflexivity. Qed.
Lemma point_subst P H S K f : subst_formula f (point P H S K)=
 point (subst_parameters f P) (subst_term f H) (subst_term f S) (subst_term f K).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,ArithmeticReadbackCostProgram.model_subst;
 cbn [subst_term];rewrite !query_limit_subst,count_limit_subst;reflexivity. Qed.
Lemma models_subst P f : subst_formula f (models P)=models (subst_parameters f P).
Proof. unfold models;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,up_parameters_subst;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition ready G P H S K (MT:derives G (source_model_f P)) (HM:derives G (point P H S K)) : derives G (conditions (instance P H S K)).
Proof. unfold conditions;apply and_intro;[exact MT|].
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HM|].
 apply and_intro;[apply ArithmeticOrderDeductions.reflexive|].
 apply and_intro;[apply ArithmeticOrderDeductions.reflexive|].
 apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply eq_reflexivity].
Defined.
Definition introduce G P H S K (BH:derives G (Le H (storage P))) (BS:derives G (Le S (storage P)))
 (BK:derives G (Le K (storage P))) (HM:derives G (point P H S K)) : derives G (models P).
Proof.
 unfold models;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>K|1=>S|_=>H end)).
 - intros [|[|[|z]]] Hz;try lia;assumption.
 - rewrite point_subst,parameters_assign;cbn [subst_term];exact HM.
Defined.
End ArithmeticReadbackStandardModelSyntax.
Print Assumptions ArithmeticReadbackStandardModelSyntax.ready.
Print Assumptions ArithmeticReadbackStandardModelSyntax.introduce.
