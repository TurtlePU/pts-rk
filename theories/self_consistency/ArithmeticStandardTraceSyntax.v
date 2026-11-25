(** Bounded induction on the literal normal target code. The output retains
    the exact standard count and certificate budget (j+1)*u. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticStandardProgram ArithmeticNormalizedProgram
 ArithmeticNeutralTraceOutput ArithmeticStandardTraceParameters ArithmeticStandardTraceBudget.
Module ArithmeticStandardTraceSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget.
Definition source P n t j u:=ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n t j u.
Definition normal P n u:=fact (source_normal_table P) (Succ (source_normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;u].
Definition prepared P i n t q j u:=ArithmeticNeutralTraceOutput.result (seed P) (trace_bound P) (trace_table P) (cost_bound P) (cost_table P) i n t q j u.
Definition output P n t j u:=prepared P u n t (budget j u) j u.
Lemma source_bounded P n t j u : bounded (source P n t j u).
Proof. apply ArithmeticStandardProgram.fact_bounded. Qed.
Lemma normal_bounded P n u : bounded (normal P n u).
Proof. apply fact_bounded. Qed.
Lemma prepared_bounded P i n t q j u : bounded (prepared P i n t q j u).
Proof. apply ArithmeticNeutralTraceOutput.result_bounded. Qed.
Lemma output_bounded P n t j u : bounded (output P n t j u).
Proof. apply prepared_bounded. Qed.
Lemma source_rename P n t j u f : rename_formula f (source P n t j u)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma source_subst P n t j u f : subst_formula f (source P n t j u)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold source;rewrite ArithmeticStandardProgram.fact_subst;reflexivity. Qed.
Lemma normal_rename P n u f : rename_formula f (normal P n u)=normal (rename_parameters f P) (rename_term f n) (rename_term f u).
Proof. unfold normal;rewrite fact_rename;reflexivity. Qed.
Lemma normal_subst P n u f : subst_formula f (normal P n u)=normal (subst_parameters f P) (subst_term f n) (subst_term f u).
Proof. unfold normal;rewrite fact_subst;reflexivity. Qed.
Lemma prepared_rename P i n t q j u f : rename_formula f (prepared P i n t q j u)=prepared (rename_parameters f P) (rename_term f i) (rename_term f n) (rename_term f t) (rename_term f q) (rename_term f j) (rename_term f u).
Proof. unfold prepared;rewrite ArithmeticNeutralTraceOutput.result_rename;reflexivity. Qed.
Lemma prepared_subst P i n t q j u f : subst_formula f (prepared P i n t q j u)=prepared (subst_parameters f P) (subst_term f i) (subst_term f n) (subst_term f t) (subst_term f q) (subst_term f j) (subst_term f u).
Proof. unfold prepared;rewrite ArithmeticNeutralTraceOutput.result_subst;reflexivity. Qed.
Lemma output_rename P n t j u f : rename_formula f (output P n t j u)=output (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold output;rewrite prepared_rename;reflexivity. Qed.
Lemma output_subst P n t j u f : subst_formula f (output P n t j u)=output (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold output;rewrite prepared_subst;reflexivity. Qed.
Definition point P u n t j:=Imp (source P n t j u) (Imp (normal P n u)
 (Imp (Le (budget j u) (seed P)) (output P n t j u))).
Definition one_at P u:=alls 3 (standard_bound P) (point (up_parameters 3 P) (up 3 u) (Var 2) (Var 1) (Var 0)).
Definition property P:=one_at (rename_parameters S P) (Var 0).
Lemma point_bounded P u n t j : bounded (point P u n t j).
Proof. apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply normal_bounded|apply bounded_imp;[constructor|apply output_bounded]]]. Qed.
Lemma at_bounded P u : bounded (one_at P u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P u n t j f : rename_formula f (point P u n t j)=point (rename_parameters f P) (rename_term f u) (rename_term f n) (rename_term f t) (rename_term f j).
Proof. unfold point;cbn [rename_formula rename_term];rewrite source_rename,normal_rename,output_rename;reflexivity. Qed.
Lemma point_subst P u n t j f : subst_formula f (point P u n t j)=point (subst_parameters f P) (subst_term f u) (subst_term f n) (subst_term f t) (subst_term f j).
Proof. unfold point;cbn [subst_formula subst_term];rewrite source_subst,normal_subst,output_subst;reflexivity. Qed.
Lemma at_rename P u f : rename_formula f (one_at P u)=one_at (rename_parameters f P) (rename_term f u).
Proof. unfold one_at;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P u f : subst_formula f (one_at P u)=one_at (subst_parameters f P) (subst_term f u).
Proof. unfold one_at;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P u : inst u (property P)=one_at P u.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior G P u v (HP:derives G (before (property P) u)) (HV:derives G (Le (Succ v) u)) : derives G (one_at P v).
Proof. pose proof (use_row G _ u v HP HV) as H;rewrite property_inst in H;exact H. Defined.
Definition use_at G P u n t j (HA:derives G (one_at P u)) (HF:derives G (source P n t j u))
 (HN:derives G (normal P n u)) (HB:derives G (Le (budget j u) (seed P))) : derives G (output P n t j u).
Proof.
 pose (a:=fun z=>match z with 0=>j|1=>t|_=>n end).
 assert (HG:forall z,z<3->derives G (Le (a z) (standard_bound P))).
 { intros [|[|[|z]]] Hz;try lia;unfold a;apply reflects;
   [exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] 2 HF)|
    exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] 1 HF)|
    exact (field_bound G (standard_table P) (Succ (standard_bound P)) Context [n;t;j;u] 0 HF)]. }
 pose proof (assigned 3 G (standard_bound P) _ a HG HA) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HF) HN) HB).
Defined.
End ArithmeticStandardTraceSyntax.
Print Assumptions ArithmeticStandardTraceSyntax.use_at.
