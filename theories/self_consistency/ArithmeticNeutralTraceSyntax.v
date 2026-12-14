(** The neutral induction holds the argument and function target fixed;
    only the current function source and actual expansion count are quantified. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceProgram ArithmeticReadbackCostProgram ArithmeticReadbackTraceBudget ArithmeticNeutralTraceOutput ArithmeticNeutralTraceParameters.
Module ArithmeticNeutralTraceSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticNeutralTraceParameters.ArithmeticNeutralTraceParameters.
Definition range P :=Add (source_bound P) (seed P).
Lemma range_rename P  rho : rename_term rho (range P )=range (rename_parameters rho P) .
Proof. destruct P;unfold range,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_term];reflexivity. Qed.
Lemma range_subst P  sigma : subst_term sigma (range P )=range (subst_parameters sigma P) .
Proof. destruct P;unfold range,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_term];reflexivity. Qed.
Definition budget_bound P j:=Le (ArithmeticReadbackTraceBudget.budget (certificate_index P) j) (seed P).
Lemma budget_bound_bounded P j : bounded (budget_bound P j).
Proof. constructor. Qed.
Lemma budget_bound_rename P j rho : rename_formula rho (budget_bound P j)=budget_bound (rename_parameters rho P) (rename_term rho j).
Proof. destruct P;unfold budget_bound,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];reflexivity. Qed.
Lemma budget_bound_subst P j sigma : subst_formula sigma (budget_bound P j)=budget_bound (subst_parameters sigma P) (subst_term sigma j).
Proof. destruct P;unfold budget_bound,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];reflexivity. Qed.
Definition count_bound P j:=Le (Add j (argument_count P)) (seed P).
Lemma count_bound_bounded P j : bounded (count_bound P j).
Proof. constructor. Qed.
Lemma count_bound_rename P j rho : rename_formula rho (count_bound P j)=count_bound (rename_parameters rho P) (rename_term rho j).
Proof. destruct P;unfold count_bound,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];reflexivity. Qed.
Lemma count_bound_subst P j sigma : subst_formula sigma (count_bound P j)=count_bound (subst_parameters sigma P) (subst_term sigma j).
Proof. destruct P;unfold count_bound,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];reflexivity. Qed.
Definition code_bound P d:=envelope (exponent (seed P) (certificate_index P)) d.
Lemma code_bound_bounded P d : bounded (code_bound P d).
Proof. constructor. Qed.
Lemma code_bound_rename P d rho : rename_formula rho (code_bound P d)=code_bound (rename_parameters rho P) (rename_term rho d).
Proof. destruct P;unfold code_bound,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticCallEnvelope.envelope_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma code_bound_subst P d sigma : subst_formula sigma (code_bound P d)=code_bound (subst_parameters sigma P) (subst_term sigma d).
Proof. destruct P;unfold code_bound,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticNaturalTotality.envelope_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition source P f d:=ArithmeticReadbackTraceProgram.fact (source_bound P) (source_table P) true (exponent (seed P) (intermediate P)) (context_length P) f d (function_target P).
Lemma source_bounded P f d : bounded (source P f d).
Proof. apply ArithmeticReadbackTraceProgram.fact_bounded. Qed.
Lemma source_rename P f d rho : rename_formula rho (source P f d)=source (rename_parameters rho P) (rename_term rho f) (rename_term rho d).
Proof. destruct P;unfold source,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackTraceProgram.fact_rename;rewrite ?exponent_rename;reflexivity. Qed.
Lemma source_subst P f d sigma : subst_formula sigma (source P f d)=source (subst_parameters sigma P) (subst_term sigma f) (subst_term sigma d).
Proof. destruct P;unfold source,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackTraceProgram.fact_subst;rewrite ?exponent_subst;reflexivity. Qed.
Definition count P d j:=ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true d j.
Lemma count_bounded P d j : bounded (count P d j).
Proof. apply ArithmeticReadbackCostProgram.fact_bounded. Qed.
Lemma count_rename P d j rho : rename_formula rho (count P d j)=count (rename_parameters rho P) (rename_term rho d) (rename_term rho j).
Proof. destruct P;unfold count,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticReadbackCostProgram.fact_rename;reflexivity. Qed.
Lemma count_subst P d j sigma : subst_formula sigma (count P d j)=count (subst_parameters sigma P) (subst_term sigma d) (subst_term sigma j).
Proof. destruct P;unfold count,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticReadbackCostProgram.fact_subst;reflexivity. Qed.
Definition output P f j:=ArithmeticNeutralTraceOutput.result (seed P) (target_bound P) (target_table P) (cost_bound P) (cost_table P) (Succ (intermediate P)) (context_length P) (binary TApp f (argument P)) (ArithmeticReadbackTraceBudget.budget (certificate_index P) j) (Add j (argument_count P)) (binary TApp (function_target P) (argument_target P)).
Lemma output_bounded P f j : bounded (output P f j).
Proof. apply ArithmeticNeutralTraceOutput.result_bounded. Qed.
Lemma output_rename P f j rho : rename_formula rho (output P f j)=output (rename_parameters rho P) (rename_term rho f) (rename_term rho j).
Proof. destruct P;unfold output,rename_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count rename_formula];rewrite ?ArithmeticNeutralTraceOutput.result_rename;rewrite ?binary_rename;reflexivity. Qed.
Lemma output_subst P f j sigma : subst_formula sigma (output P f j)=output (subst_parameters sigma P) (subst_term sigma f) (subst_term sigma j).
Proof. destruct P;unfold output,subst_parameters,map_parameters;cbn [seed intermediate certificate_index source_bound source_table normal_bound syntax_table syntax_size normal_table target_bound target_table cost_bound cost_table context_length argument argument_certificate argument_target function_target argument_count subst_formula];rewrite ?ArithmeticNeutralTraceOutput.result_subst;reflexivity. Qed.
Definition point P d f j:=Imp (budget_bound P j) (Imp (count_bound P j) (Imp (code_bound P d)
 (Imp (source P f d) (Imp (count P d j) (output P f j))))).
Definition one_at P d:=alls 2 (range P) (point (up_parameters 2 P) (up 2 d) (Var 1) (Var 0)).
Definition property P:=one_at (rename_parameters S P) (Var 0).
Lemma point_bounded P d f j : bounded (point P d f j).
Proof. apply bounded_imp;[apply budget_bound_bounded|apply bounded_imp;[apply count_bound_bounded|apply bounded_imp;[apply code_bound_bounded|apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply count_bounded|apply output_bounded]]]]]. Qed.
Lemma at_bounded P d : bounded (one_at P d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P d f j rho : rename_formula rho (point P d f j)=point (rename_parameters rho P) (rename_term rho d) (rename_term rho f) (rename_term rho j).
Proof. unfold point;cbn [rename_formula];rewrite budget_bound_rename,count_bound_rename,code_bound_rename,source_rename,count_rename,output_rename;reflexivity. Qed.
Lemma point_subst P d f j sigma : subst_formula sigma (point P d f j)=point (subst_parameters sigma P) (subst_term sigma d) (subst_term sigma f) (subst_term sigma j).
Proof. unfold point;cbn [subst_formula];rewrite budget_bound_subst,count_bound_subst,code_bound_subst,source_subst,count_subst,output_subst;reflexivity. Qed.
Lemma at_rename P d rho : rename_formula rho (one_at P d)=one_at (rename_parameters rho P) (rename_term rho d).
Proof. unfold one_at;rewrite all_block_rename,point_rename,range_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P d sigma : subst_formula sigma (one_at P d)=one_at (subst_parameters sigma P) (subst_term sigma d).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,range_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P d : inst d (property P)=one_at P d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P rho : rename_formula (lift_rename rho) (property P)=property (rename_parameters rho P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior G P d a (HP:derives G (before (property P) d)) (HA:derives G (Le (Succ a) d)) : derives G (one_at P a).
Proof. pose proof (use_row G _ d a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P d f j (HA:derives G (one_at P d)) (HB:derives G (budget_bound P j))
 (HJ:derives G (count_bound P j)) (HD:derives G (code_bound P d))
 (HF:derives G (source P f d)) (HC:derives G (count P d j)) : derives G (output P f j).
Proof.
 pose (s:=fun z=>match z with 0=>j|_=>f end).
 assert (HG:forall z,z<2->derives G (Le (s z) (range P))).
 { intros [|[|z]] Hz;try lia;unfold s,range.
   - eapply transitive;[eapply transitive;[apply extend_right|exact HJ]|apply extend_left].
   - eapply transitive;[apply reflects|apply extend_right].
     exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticReadbackTraceProgram.slot true)
      [exponent (seed P) (intermediate P);context_length P;f;d;function_target P] 2 HF). }
 pose proof (assigned 2 G (range P) _ s HG HA) as H.
 rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HB) HJ) HD) HF) HC).
Defined.
End ArithmeticNeutralTraceSyntax.
Print Assumptions ArithmeticNeutralTraceSyntax.prior.
Print Assumptions ArithmeticNeutralTraceSyntax.use_at.
