(** Bounded numerical induction invariant for original Scope of offset outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticOffsetShiftCoherenceSyntax.
Module ArithmeticOffsetScopeSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Definition point P n k t d u:=Imp (renamed P k d t u)
 (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n d;u]).
Definition range P n k t d:=alls 1 (offset_bound P)
 (point (up_parameters 1 P) (up 1 n) (up 1 k) (up 1 t) (up 1 d) (Var 0)).
Definition at_offset P B n k t d:=Imp (Le d B) (range P n k t d).
Definition property P B n k t:=at_offset (rename_parameters Datatypes.S P) (shift_term B) (shift_term n) (shift_term k) (shift_term t) (Var 0).
Lemma point_bounded P n k t d u : bounded (point P n k t d u).
Proof. unfold point,renamed;apply bounded_imp;apply fact_bounded. Qed.
Lemma range_bounded P n k t d : bounded (range P n k t d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_bounded P B n k t d : bounded (at_offset P B n k t d).
Proof. apply bounded_imp;[constructor|apply range_bounded]. Qed.
Lemma point_rename P n k t d u f : rename_formula f (point P n k t d u)=
 point (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite renamed_rename,fact_rename;reflexivity. Qed.
Lemma point_subst P n k t d u f : subst_formula f (point P n k t d u)=
 point (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite renamed_subst,fact_subst;reflexivity. Qed.
Lemma range_rename P n k t d f : rename_formula f (range P n k t d)=range (rename_parameters f P) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f d).
Proof. unfold range;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma range_subst P n k t d f : subst_formula f (range P n k t d)=range (subst_parameters f P) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_rename P B n k t d f : rename_formula f (at_offset P B n k t d)=at_offset (rename_parameters f P) (rename_term f B) (rename_term f n) (rename_term f k) (rename_term f t) (rename_term f d).
Proof. unfold at_offset;cbn [rename_formula];rewrite range_rename;reflexivity. Qed.
Lemma at_subst P B n k t d f : subst_formula f (at_offset P B n k t d)=at_offset (subst_parameters f P) (subst_term f B) (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_subst;reflexivity. Qed.
Lemma property_inst P B n k t d : inst d (property P B n k t)=at_offset P B n k t d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma parameters_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Lemma property_next P B n k t : subst_formula next_subst (property P B n k t)=
 at_offset (rename_parameters Datatypes.S P) (shift_term B) (shift_term n) (shift_term k) (shift_term t) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,parameters_next,!next_shift;reflexivity. Qed.
Definition use_range G P n k t d u (HP:derives G (range P n k t d)) (HF:derives G (renamed P k d t u)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n d;u]).
Proof.
 pose (a:=fun _ : nat=>u).
 assert (HA:forall z,z<1->derives G (Le (a z) (offset_bound P))) by
 (intros z Hz;exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P k d t u 3 HF)).
 pose proof (assigned 1 G (offset_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
End ArithmeticOffsetScopeSyntax.
Print Assumptions ArithmeticOffsetScopeSyntax.use_range.
