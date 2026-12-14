(** Constructible fixed tables for structural readback, including the one
    final enlarged original table used for erasure. Original source models
    remain explicit; none of the six new models is an assumed input. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticFiniteSetActions
 ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceLimits.
Module ArithmeticStandardTraceModelSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceLimits.ArithmeticStandardTraceLimits.
Definition original P:=And (syntax_model_f P) (And (source_normal_model_f P) (And (path_model_f P) (And (standard_model_f P) (Eq Zero Zero)))).
Lemma original_bounded P : bounded (original P).
Proof. unfold original;apply bounded_and;[apply syntax_model_bounded|];apply bounded_and;[apply source_normal_model_bounded|];apply bounded_and;[apply path_model_bounded|];apply bounded_and;[apply standard_model_bounded|];constructor. Qed.
Lemma original_rename P f : rename_formula f (original P)=original (rename_parameters f P).
Proof. unfold original;cbn [rename_formula];rewrite syntax_model_rename,source_normal_model_rename,path_model_rename,standard_model_rename;reflexivity. Qed.
Lemma original_subst P f : subst_formula f (original P)=original (subst_parameters f P).
Proof. unfold original;cbn [subst_formula];rewrite syntax_model_subst,source_normal_model_subst,path_model_subst,standard_model_subst;reflexivity. Qed.
Definition original_syntax G P (HO:derives G (original P)) : derives G (syntax_model_f P).
Proof. eapply and_left;exact HO. Defined.
Definition original_normal G P (HO:derives G (original P)) : derives G (source_normal_model_f P).
Proof. eapply and_left;eapply and_right;exact HO. Defined.
Definition original_path G P (HO:derives G (original P)) : derives G (path_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HO. Defined.
Definition original_standard G P (HO:derives G (original P)) : derives G (standard_model_f P).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HO. Defined.
Definition instance P R T H J K:=StandardTraceParameters (bound P)
 (syntax_bound P) (syntax_table P) (source_normal_bound P) (source_normal_table P)
 (path_bound P) (path_table P) (standard_bound P) (standard_table P)
 (syntax_limit P) R (normal_limit P) T H (trace_limit P) J (cost_limit P) K.
Lemma instance_rename P R T H J K f : rename_parameters f (instance P R T H J K)=
 instance (rename_parameters f P) (rename_term f R) (rename_term f T) (rename_term f H) (rename_term f J) (rename_term f K).
Proof. unfold instance,rename_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table];rewrite bound_rename,syntax_limit_rename,normal_limit_rename,trace_limit_rename,cost_limit_rename;reflexivity. Qed.
Lemma instance_subst P R T H J K f : subst_parameters f (instance P R T H J K)=
 instance (subst_parameters f P) (subst_term f R) (subst_term f T) (subst_term f H) (subst_term f J) (subst_term f K).
Proof. unfold instance,subst_parameters,map_parameters;cbn [seed syntax_bound syntax_table source_normal_bound source_normal_table path_bound path_table standard_bound standard_table target_syntax_bound target_syntax_table normal_bound normal_table lifted_path_table trace_bound trace_table cost_bound cost_table];rewrite bound_subst,syntax_limit_subst,normal_limit_subst,trace_limit_subst,cost_limit_subst;reflexivity. Qed.
Definition point P R T H J K U:=And (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))) (And (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))) (And (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H) (And (ArithmeticReadbackTraceProgram.model (trace_limit P) T (Succ (normal_limit P)) J) (And (ArithmeticReadbackCostProgram.model (cost_limit P) T (Succ (normal_limit P)) K) (And (ArithmeticNormalizedFacts.model (erasure_limit P) R (Succ (syntax_limit P)) U (Succ (erasure_limit P))) (Eq Zero Zero)))))).
Definition package P:=exists_block 6 (storage P) (point (up_parameters 6 P) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_bounded P R T H J K U : bounded (point P R T H J K U).
Proof. unfold point;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|];apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|];apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|];apply bounded_and;[apply ArithmeticReadbackTraceProgram.model_bounded|];apply bounded_and;[apply ArithmeticReadbackCostProgram.model_bounded|];apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|];constructor. Qed.
Lemma package_bounded P : bounded (package P).
Proof. apply exists_bounded,point_bounded. Qed.
Lemma point_rename P R T H J K U f : rename_formula f (point P R T H J K U)=
 point (rename_parameters f P) (rename_term f R) (rename_term f T) (rename_term f H) (rename_term f J) (rename_term f K) (rename_term f U).
Proof. unfold point;cbn [rename_formula];rewrite !ArithmeticCheckerFacts.model_rename,!ArithmeticNormalizedFacts.model_rename,!ArithmeticHeadPathProgram.model_rename,!ArithmeticReadbackTraceProgram.model_rename,!ArithmeticReadbackCostProgram.model_rename;cbn [rename_term];
 rewrite !syntax_limit_rename,!normal_limit_rename,!trace_limit_rename,!cost_limit_rename,!erasure_limit_rename;reflexivity. Qed.
Lemma package_rename P f : rename_formula f (package P)=package (rename_parameters f P).
Proof. unfold package;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_rename,storage_rename,up_parameters_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma point_subst P R T H J K U f : subst_formula f (point P R T H J K U)=
 point (subst_parameters f P) (subst_term f R) (subst_term f T) (subst_term f H) (subst_term f J) (subst_term f K) (subst_term f U).
Proof. unfold point;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticNeutralTraceSetup.normalized_subst,!ArithmeticHeadPathProgram.model_subst,!ArithmeticReadbackTraceProgram.model_subst,!ArithmeticReadbackCostProgram.model_subst;cbn [subst_term];
 rewrite !syntax_limit_subst,!normal_limit_subst,!trace_limit_subst,!cost_limit_subst,!erasure_limit_subst;reflexivity. Qed.
Lemma package_subst P f : subst_formula f (package P)=package (subst_parameters f P).
Proof. unfold package;rewrite ArithmeticGroundHornSyntax.block_subst,point_subst,storage_subst,up_parameters_subst;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Definition target_syntax G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticCheckerFacts.model (syntax_limit P) R (Succ (syntax_limit P))).
Proof. eapply and_left;exact HM. Defined.
Definition target_normal G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticNormalizedFacts.model (normal_limit P) R (Succ (syntax_limit P)) T (Succ (normal_limit P))).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition target_path G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticHeadPathProgram.model (path_bound P) T (Succ (normal_limit P)) H).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_trace G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticReadbackTraceProgram.model (trace_limit P) T (Succ (normal_limit P)) J).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_cost G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticReadbackCostProgram.model (cost_limit P) T (Succ (normal_limit P)) K).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition target_erasure G P R T H J K U (HM:derives G (point P R T H J K U)) : derives G (ArithmeticNormalizedFacts.model (erasure_limit P) R (Succ (syntax_limit P)) U (Succ (erasure_limit P))).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition ready G P R T H J K U (HO:derives G (original P)) (HM:derives G (point P R T H J K U)) :
 derives G (conditions (instance P R T H J K)).
Proof. unfold conditions.
 apply and_intro;[exact (original_syntax G P HO)|].
 apply and_intro;[exact (target_syntax G P R T H J K U HM)|].
 apply and_intro;[exact (original_normal G P HO)|].
 apply and_intro;[exact (target_normal G P R T H J K U HM)|].
 apply and_intro;[exact (original_path G P HO)|].
 apply and_intro;[exact (target_path G P R T H J K U HM)|].
 apply and_intro;[exact (original_standard G P HO)|].
 apply and_intro;[exact (target_trace G P R T H J K U HM)|].
 apply and_intro;[exact (target_cost G P R T H J K U HM)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply extend_right|].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[apply normal_cover|].
 apply and_intro;[apply path_cover|].
 apply and_intro;[apply standard_cover|].
 apply eq_reflexivity.
Defined.
Definition introduce G P R T H J K U
 (BR:derives G (Le R (storage P)))
 (BT:derives G (Le T (storage P)))
 (BH:derives G (Le H (storage P)))
 (BJ:derives G (Le J (storage P)))
 (BK:derives G (Le K (storage P)))
 (BU:derives G (Le U (storage P)))
 (HM:derives G (point P R T H J K U)) : derives G (package P).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun z=>match z with 0=>U|1=>K|2=>J|3=>H|4=>T|_=>R end)).
 - intros [|[|[|[|[|[|z]]]]]] Hz;try lia;assumption.
 - rewrite point_subst,parameters_assign;cbn [subst_term];exact HM.
Defined.
End ArithmeticStandardTraceModelSyntax.
Print Assumptions ArithmeticStandardTraceModelSyntax.ready.
Print Assumptions ArithmeticStandardTraceModelSyntax.introduce.
