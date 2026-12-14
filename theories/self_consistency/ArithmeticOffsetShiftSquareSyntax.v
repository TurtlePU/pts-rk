(** Bounded direct-offset invariant for ordered original Shift commutation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetShiftProgram.
Module ArithmeticOffsetShiftSquareSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.
Definition output P j u v:=fact (shift_table P) (Succ (shift_bound P)) Shift [j;u;v].
Definition point P j k t s d u v:=Imp (offset P k d t u)
 (Imp (offset P (Succ k) d s v) (output P j u v)).
Definition range P j k t s d:=alls 2 (offset_bound P)
 (point (up_parameters 2 P) (up 2 j) (up 2 k) (up 2 t) (up 2 s) (up 2 d) (Var 1) (Var 0)).
Definition at_offset P j k t s d:=Imp (Le d (source_bound P)) (range P j k t s d).
Definition property P j k t s:=at_offset (rename_parameters S P)
 (shift_term j) (shift_term k) (shift_term t) (shift_term s) (Var 0).
Lemma point_bounded P j k t s d u v : bounded (point P j k t s d u v).
Proof. unfold point,offset,output;repeat apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P j k t s d : bounded (at_offset P j k t s d).
Proof. apply bounded_imp;[constructor|apply alls_bounded,point_bounded]. Qed.
Lemma output_rename P j u v f : rename_formula f (output P j u v)=output (rename_parameters f P) (rename_term f j) (rename_term f u) (rename_term f v).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P j u v f : subst_formula f (output P j u v)=output (subst_parameters f P) (subst_term f j) (subst_term f u) (subst_term f v).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Lemma point_rename P j k t s d u v f : rename_formula f (point P j k t s d u v)=point (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f t) (rename_term f s) (rename_term f d) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !offset_rename,output_rename;reflexivity. Qed.
Lemma point_subst P j k t s d u v f : subst_formula f (point P j k t s d u v)=point (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f t) (subst_term f s) (subst_term f d) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !offset_subst,output_subst;reflexivity. Qed.
Lemma range_rename P j k t s d f : rename_formula f (range P j k t s d)=range (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f t) (rename_term f s) (rename_term f d).
Proof. unfold range;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma range_subst P j k t s d f : subst_formula f (range P j k t s d)=range (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f t) (subst_term f s) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_rename P j k t s d f : rename_formula f (at_offset P j k t s d)=at_offset (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f t) (rename_term f s) (rename_term f d).
Proof. unfold at_offset;cbn [rename_formula];rewrite range_rename;reflexivity. Qed.
Lemma at_subst P j k t s d f : subst_formula f (at_offset P j k t s d)=at_offset (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f t) (subst_term f s) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_subst;reflexivity. Qed.
Lemma property_inst P j k t s d : inst d (property P j k t s)=at_offset P j k t s d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next P j k t s : subst_formula next_subst (property P j k t s)=
 at_offset (rename_parameters S P) (shift_term j) (shift_term k) (shift_term t) (shift_term s) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,ArithmeticOffsetSubstitutionSyntax.parameters_next,!next_shift;reflexivity. Qed.
Definition use_range G P j k t s d u v (HP:derives G (range P j k t s d))
 (HU:derives G (offset P k d t u)) (HV:derives G (offset P (Succ k) d s v)) : derives G (output P j u v).
Proof.
 pose (a:=fun z:nat=>match z with 0=>v|_=>u end).
 assert (HA:forall z,z<2->derives G (Le (a z) (offset_bound P))).
 { intros [|[|z]] Hz;try lia;[exact (field G P (Succ k) d s v 3 HV)|exact (field G P k d t u 3 HU)]. }
 pose proof (assigned 2 G (offset_bound P) _ a HA HP) as H;
 rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term a] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HU) HV).
Defined.
End ArithmeticOffsetShiftSquareSyntax.
Print Assumptions ArithmeticOffsetShiftSquareSyntax.use_range.
