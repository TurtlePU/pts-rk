(** Bounded head-path induction retaining an actual trace and exact count.
    The intermediate envelope and all target models remain fixed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHeadPathProgram ArithmeticNeutralTraceOutput ArithmeticHeadTraceParameters.
Module ArithmeticHeadTraceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHeadTraceParameters.ArithmeticHeadTraceParameters.
Definition output P n t q j:=ArithmeticNeutralTraceOutput.result (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) (intermediate P) n t q j (final_target P).
Lemma output_bounded P n t q j : bounded (output P n t q j).
Proof. apply ArithmeticNeutralTraceOutput.result_bounded. Qed.
Lemma output_rename P n t q j f : rename_formula f (output P n t q j)=output (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f q) (rename_term f j).
Proof. destruct P;unfold output,rename_parameters,map_parameters;rewrite ArithmeticNeutralTraceOutput.result_rename;reflexivity. Qed.
Lemma output_subst P n t q j f : subst_formula f (output P n t q j)=output (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f q) (subst_term f j).
Proof. destruct P;unfold output,subst_parameters,map_parameters;rewrite ArithmeticNeutralTraceOutput.result_subst;reflexivity. Qed.
Definition path P n t h u:=ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t h u.
Lemma path_bounded P n t h u : bounded (path P n t h u).
Proof. apply ArithmeticHeadPathProgram.fact_bounded. Qed.
Lemma path_rename P n t h u f : rename_formula f (path P n t h u)=path (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f h) (rename_term f u).
Proof. destruct P;unfold path,rename_parameters,map_parameters;rewrite ArithmeticHeadPathProgram.fact_rename;reflexivity. Qed.
Lemma path_subst P n t h u f : subst_formula f (path P n t h u)=path (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f h) (subst_term f u).
Proof. destruct P;unfold path,subst_parameters,map_parameters;rewrite ArithmeticHeadPathProgram.fact_subst;reflexivity. Qed.
Definition point P h n t u q j:=Imp (path P n t h u)
 (Imp (Le (Add h q) (seed P)) (Imp (Le (Add h j) (seed P))
 (Imp (output P n u q j) (output P n t (Add h q) (Add h j))))).
Definition one_at P h:=alls 5 (seed P) (point (up_parameters 5 P) (up 5 h) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=one_at (rename_parameters S P) (Var 0).
Lemma point_bounded P h n t u q j : bounded (point P h n t u q j).
Proof. apply bounded_imp;[apply path_bounded|apply bounded_imp;[constructor|apply bounded_imp;[constructor|apply bounded_imp;apply output_bounded]]]. Qed.
Lemma at_bounded P h : bounded (one_at P h).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P h n t u q j f : rename_formula f (point P h n t u q j)=point (rename_parameters f P) (rename_term f h) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f q) (rename_term f j).
Proof. unfold point;cbn [rename_formula rename_term];rewrite path_rename,!output_rename;reflexivity. Qed.
Lemma point_subst P h n t u q j f : subst_formula f (point P h n t u q j)=point (subst_parameters f P) (subst_term f h) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f q) (subst_term f j).
Proof. unfold point;cbn [subst_formula subst_term];rewrite path_subst,!output_subst;reflexivity. Qed.
Lemma at_rename P h f : rename_formula f (one_at P h)=one_at (rename_parameters f P) (rename_term f h).
Proof. unfold one_at;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P h f : subst_formula f (one_at P h)=one_at (subst_parameters f P) (subst_term f h).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P h : inst h (property P)=one_at P h.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior G P h k (HP:derives G (before (property P) h)) (HK:derives G (Le (Succ k) h)) : derives G (one_at P k).
Proof. pose proof (use_row G _ h k HP HK) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P h n t u q j (HA:derives G (one_at P h)) (HV:derives G (Le (path_bound P) (seed P)))
 (HF:derives G (path P n t h u)) (HQ:derives G (Le (Add h q) (seed P)))
 (HJ:derives G (Le (Add h j) (seed P))) (HR:derives G (output P n u q j)) : derives G (output P n t (Add h q) (Add h j)).
Proof.
 pose (a:=fun z=>match z with 0=>j|1=>q|2=>u|3=>t|_=>n end).
 assert (HG:forall z,z<5->derives G (Le (a z) (seed P))).
 { intros [|[|[|[|[|z]]]]] Hz;try lia;unfold a.
   - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact HJ].
   - eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact HQ].
   - eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;h;u] 3 HF)|exact HV].
   - eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;h;u] 1 HF)|exact HV].
   - eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;h;u] 0 HF)|exact HV]. }
 pose proof (assigned 5 G (seed P) _ a HG HA) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HF) HQ) HJ) HR).
Defined.
End ArithmeticHeadTraceSyntax.
Print Assumptions ArithmeticHeadTraceSyntax.prior.
Print Assumptions ArithmeticHeadTraceSyntax.use_at.
