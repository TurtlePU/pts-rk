(** The application argument stays fixed during bounded head-count induction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHeadPathProgram ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds.
Module ArithmeticHeadApplicationSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters
 ArithmeticHeadApplicationBounds.ArithmeticHeadApplicationBounds.
Definition source P n t j u:=ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t j u.
Definition scope P n x:=fact (base_table P) (Succ (base_bound P)) Scope [n;x].
Definition output P n t j u x:=ArithmeticHeadPathProgram.fact (limit P) (target_path_table P) n (application t x) j (application u x).
Lemma source_bounded P n t j u : bounded (source P n t j u).
Proof. apply ArithmeticHeadPathProgram.fact_bounded. Qed.
Lemma source_rename P n t j u f : rename_formula f (source P n t j u)=source (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u).
Proof. unfold source;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term map];rewrite ?limit_rename,?application_rename;reflexivity. Qed.
Lemma source_subst P n t j u f : subst_formula f (source P n t j u)=source (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u).
Proof. unfold source;rewrite ArithmeticHeadPathProgram.fact_subst;cbn [subst_term map];rewrite ?limit_subst,?application_subst;reflexivity. Qed.
Lemma scope_bounded P n x : bounded (scope P n x).
Proof. apply fact_bounded. Qed.
Lemma scope_rename P n x f : rename_formula f (scope P n x)=scope (rename_parameters f P) (rename_term f n) (rename_term f x).
Proof. unfold scope;rewrite fact_rename;cbn [rename_term map];rewrite ?limit_rename,?application_rename;reflexivity. Qed.
Lemma scope_subst P n x f : subst_formula f (scope P n x)=scope (subst_parameters f P) (subst_term f n) (subst_term f x).
Proof. unfold scope;rewrite fact_subst;cbn [subst_term map];rewrite ?limit_subst,?application_subst;reflexivity. Qed.
Lemma output_bounded P n t j u x : bounded (output P n t j u x).
Proof. apply ArithmeticHeadPathProgram.fact_bounded. Qed.
Lemma output_rename P n t j u x f : rename_formula f (output P n t j u x)=output (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f j) (rename_term f u) (rename_term f x).
Proof. unfold output;rewrite ArithmeticHeadPathProgram.fact_rename;cbn [rename_term map];rewrite ?limit_rename,?application_rename;reflexivity. Qed.
Lemma output_subst P n t j u x f : subst_formula f (output P n t j u x)=output (subst_parameters f P) (subst_term f n) (subst_term f t) (subst_term f j) (subst_term f u) (subst_term f x).
Proof. unfold output;rewrite ArithmeticHeadPathProgram.fact_subst;cbn [subst_term map];rewrite ?limit_subst,?application_subst;reflexivity. Qed.
Definition point P j n t u x:=Imp (source P n t j u) (Imp (scope P n x) (output P n t j u x)).
Definition at_code P j:=alls 4 (base P) (point (up_parameters 4 P) (up 4 j) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P j n t u x : bounded (point P j n t u x).
Proof. apply bounded_imp;[apply source_bounded|apply bounded_imp;[apply scope_bounded|apply output_bounded]]. Qed.
Lemma at_bounded P j : bounded (at_code P j).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P j n t u x f : rename_formula f (point P j n t u x)=point (rename_parameters f P) (rename_term f j) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f x).
Proof. unfold point;cbn [rename_formula];rewrite source_rename,scope_rename,output_rename;reflexivity. Qed.
Lemma point_subst P j n t u x f : subst_formula f (point P j n t u x)=point (subst_parameters f P) (subst_term f j) (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f x).
Proof. unfold point;cbn [subst_formula];rewrite source_subst,scope_subst,output_subst;reflexivity. Qed.
Lemma at_rename P j f : rename_formula f (at_code P j)=at_code (rename_parameters f P) (rename_term f j).
Proof. unfold at_code;rewrite all_block_rename,point_rename,base_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P j f : subst_formula f (at_code P j)=at_code (subst_parameters f P) (subst_term f j).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,base_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P j : inst j (property P)=at_code P j.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition source_field G P n t j u z (HF:derives G (source P n t j u)) : derives G (Le (nth z [n;t;j;u] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;j;u] z HF)|apply path_cover]. Defined.
Definition scope_field G P n x z (HF:derives G (scope P n x)) : derives G (Le (nth z [n;x] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (base_table P) (Succ (base_bound P)) Scope [n;x] z HF)|apply syntax_cover]. Defined.
Definition root_bound G P n t j u x (HP:derives G (source P n t j u)) (HX:derives G (scope P n x)) :
 derives G (Le (ArithmeticHeadPathProgram.query n (application t x) j (application u x)) (limit P)).
Proof. apply query_bound;[exact (source_field G P n t j u 0 HP)|exact (source_field G P n t j u 1 HP)|
 exact (source_field G P n t j u 2 HP)|exact (source_field G P n t j u 3 HP)|exact (scope_field G P n x 1 HX)]. Defined.
Definition use_at G P j n t u x (HA:derives G (at_code P j))
 (HP:derives G (source P n t j u)) (HX:derives G (scope P n x)) : derives G (output P n t j u x).
Proof.
 pose (a:=fun z=>match z with 0=>x|1=>u|2=>t|_=>n end).
 assert (HB:forall z,z<4->derives G (Le (a z) (base P))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold a;
 [exact (scope_field G P n x 1 HX)|exact (source_field G P n t j u 3 HP)|
 exact (source_field G P n t j u 1 HP)|exact (source_field G P n t j u 0 HP)]. }
 pose proof (assigned 4 G (base P) _ a HB HA) as K;rewrite point_subst,parameters_assign,assign_up in K.
 exact (imp_elim _ _ _ (imp_elim _ _ _ K HP) HX).
Defined.
Definition prior_value G P j i (HP:derives G (before (property P) j)) (HI:derives G (Le (Succ i) j)) : derives G (at_code P i).
Proof. pose proof (use_row G _ j i HP HI) as K;rewrite property_inst in K;exact K. Defined.
End ArithmeticHeadApplicationSyntax.
Print Assumptions ArithmeticHeadApplicationSyntax.root_bound.
Print Assumptions ArithmeticHeadApplicationSyntax.use_at.
