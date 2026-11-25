(** Bounded source-code induction comparing adjacent offset outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds.
Module ArithmeticOffsetShiftCoherenceSyntax.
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
Definition point P t k d u v:=Imp (renamed P k d t u) (Imp (renamed P k (Succ d) t v) (shifted P k u v)).
Definition at_code P t:=alls 4 (offset_bound P) (point (up_parameters 4 P) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property P:=at_code (rename_parameters Datatypes.S P) (Var 0).
Lemma point_bounded P t k d u v : bounded (point P t k d u v).
Proof. unfold point,renamed,shifted;repeat apply bounded_imp;apply fact_bounded. Qed.
Lemma at_bounded P t : bounded (at_code P t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_rename P t k d u v f : rename_formula f (point P t k d u v)=point (rename_parameters f P) (rename_term f t) (rename_term f k) (rename_term f d) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !renamed_rename,shifted_rename;reflexivity. Qed.
Lemma point_subst P t k d u v f : subst_formula f (point P t k d u v)=point (subst_parameters f P) (subst_term f t) (subst_term f k) (subst_term f d) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !renamed_subst,shifted_subst;reflexivity. Qed.
Lemma at_rename P t f : rename_formula f (at_code P t)=at_code (rename_parameters f P) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst P t f : subst_formula f (at_code P t)=at_code (subst_parameters f P) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst P t : inst t (property P)=at_code P t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst;reflexivity. Qed.
Lemma property_rename P f : rename_formula (lift_rename f) (property P)=property (rename_parameters f P).
Proof. unfold property;rewrite at_rename,parameters_shift;reflexivity. Qed.
Lemma past_property P : past (property P)=before (property (rename_parameters Datatypes.S P)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition prior_value G P t a (HP:derives G (before (property P) t)) (HA:derives G (Le (Succ a) t)) : derives G (at_code P a).
Proof. pose proof (use_row G _ t a HP HA) as H;rewrite property_inst in H;exact H. Defined.
Definition renamed_field G P k d t u j (H:derives G (renamed P k d t u)) : derives G (Le (nth j [k;d;t;u] Zero) (offset_bound P)).
Proof. apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;d;t;u] j H). Defined.
Definition use_at G P t k d u v (HP:derives G (at_code P t))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) : derives G (shifted P k u v).
Proof.
 pose (a:=fun z=>match z with 0=>v|1=>u|2=>d|_=>k end).
 assert (HA:forall z,z<4->derives G (Le (a z) (offset_bound P))).
 { intros [|[|[|[|z]]]] Hz;try lia;unfold a.
 - exact (renamed_field G P k (Succ d) t v 3 HV).
 - exact (renamed_field G P k d t u 3 HU).
 - exact (renamed_field G P k d t u 1 HU).
 - exact (renamed_field G P k d t u 0 HU). }
 pose proof (assigned 4 G (offset_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HU) HV).
Defined.
End ArithmeticOffsetShiftCoherenceSyntax.
Print Assumptions ArithmeticOffsetShiftCoherenceSyntax.use_at.
