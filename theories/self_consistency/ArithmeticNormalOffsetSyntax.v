(** One bounded offset invariant for Normal and AtomicNormal. The normal
    relation and its original syntax model stay fixed at every depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetScopeSyntax.
Module ArithmeticNormalOffsetSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup.
Definition normal q V T n u:=ArithmeticNormalizedFacts.fact T (Succ V) (normal_op q) [n;u].
Lemma normal_bounded q V T n u : bounded (normal q V T n u).
Proof. apply ArithmeticNormalizedFacts.fact_bounded. Qed.
Lemma normal_rename q V T n u f : rename_formula f (normal q V T n u)=
 normal q (rename_term f V) (rename_term f T) (rename_term f n) (rename_term f u).
Proof. unfold normal;rewrite ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma normal_subst q V T n u f : subst_formula f (normal q V T n u)=
 normal q (subst_term f V) (subst_term f T) (subst_term f n) (subst_term f u).
Proof. unfold normal,ArithmeticNormalizedFacts.fact;rewrite fact_subst;reflexivity. Qed.
Definition point q P V T n k t d u:=Imp (renamed P k d t u) (normal q V T (Add n d) u).
Definition range q P V T n k t d:=alls 1 (offset_bound P)
 (point q (up_parameters 1 P) (up 1 V) (up 1 T) (up 1 n) (up 1 k) (up 1 t) (up 1 d) (Var 0)).
Definition at_offset q P V T B n k t d:=Imp (Le d B) (range q P V T n k t d).
Definition property q P V T B n k t:=at_offset q (rename_parameters S P)
 (shift_term V) (shift_term T) (shift_term B) (shift_term n) (shift_term k) (shift_term t) (Var 0).
Lemma point_bounded q P V T n k t d u : bounded (point q P V T n k t d u).
Proof. apply bounded_imp;[unfold renamed;apply fact_bounded|apply normal_bounded]. Qed.
Lemma range_bounded q P V T n k t d : bounded (range q P V T n k t d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_bounded q P V T B n k t d : bounded (at_offset q P V T B n k t d).
Proof. apply bounded_imp;[constructor|apply range_bounded]. Qed.
Lemma point_rename q P V T n k t d u f : rename_formula f (point q P V T n k t d u)=
 point q (rename_parameters f P) (rename_term f V) (rename_term f T) (rename_term f n)
 (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite renamed_rename,normal_rename;reflexivity. Qed.
Lemma point_subst q P V T n k t d u f : subst_formula f (point q P V T n k t d u)=
 point q (subst_parameters f P) (subst_term f V) (subst_term f T) (subst_term f n)
 (subst_term f k) (subst_term f t) (subst_term f d) (subst_term f u).
Proof. unfold point;cbn [subst_formula];rewrite renamed_subst,normal_subst;reflexivity. Qed.
Lemma range_rename q P V T n k t d f : rename_formula f (range q P V T n k t d)=
 range q (rename_parameters f P) (rename_term f V) (rename_term f T) (rename_term f n)
 (rename_term f k) (rename_term f t) (rename_term f d).
Proof. unfold range;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;
 cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma range_subst q P V T n k t d f : subst_formula f (range q P V T n k t d)=
 range q (subst_parameters f P) (subst_term f V) (subst_term f T) (subst_term f n)
 (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;
 cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_subst q P V T B n k t d f : subst_formula f (at_offset q P V T B n k t d)=
 at_offset q (subst_parameters f P) (subst_term f V) (subst_term f T) (subst_term f B)
 (subst_term f n) (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_subst;reflexivity. Qed.
Lemma property_inst q P V T B n k t d : inst d (property q P V T B n k t)=at_offset q P V T B n k t d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next q P V T B n k t : subst_formula next_subst (property q P V T B n k t)=
 at_offset q (rename_parameters S P) (shift_term V) (shift_term T) (shift_term B)
 (shift_term n) (shift_term k) (shift_term t) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,ArithmeticOffsetScopeSyntax.parameters_next,!next_shift;reflexivity. Qed.
Definition use_range G q P V T n k t d u (HP:derives G (range q P V T n k t d))
 (HF:derives G (renamed P k d t u)) : derives G (normal q V T (Add n d) u).
Proof.
 pose (a:=fun _ : nat=>u).
 assert (HA:forall z,z<1->derives G (Le (a z) (offset_bound P))) by
 (intros z Hz;exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P k d t u 3 HF)).
 pose proof (assigned 1 G (offset_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ H HF).
Defined.
End ArithmeticNormalOffsetSyntax.
Print Assumptions ArithmeticNormalOffsetSyntax.use_range.
