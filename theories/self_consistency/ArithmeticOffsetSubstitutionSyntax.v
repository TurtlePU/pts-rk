(** Bounded numerical offset induction for original substitution. The induction ranges over actual offset witnesses, with fixed models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram.
Module ArithmeticOffsetSubstitutionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.

Definition offset P k d t u:=ArithmeticOffsetShiftProgram.fact (offset_table P) (Succ (offset_bound P)) k d t u.
Lemma offset_rename P k d t u f : rename_formula f (offset P k d t u)=offset (rename_parameters f P) (rename_term f k) (rename_term f d) (rename_term f t) (rename_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_rename;reflexivity. Qed.
Lemma offset_subst P k d t u f : subst_formula f (offset P k d t u)=offset (subst_parameters f P) (subst_term f k) (subst_term f d) (subst_term f t) (subst_term f u).
Proof. unfold offset;rewrite ArithmeticOffsetShiftProgram.fact_subst;reflexivity. Qed.
Definition output P j v h x:=fact (target_table P) (Succ (target_bound P)) Substitute [j;v;h;x].
Lemma output_rename P j v h x f : rename_formula f (output P j v h x)=output (rename_parameters f P) (rename_term f j) (rename_term f v) (rename_term f h) (rename_term f x).
Proof. unfold output;rewrite fact_rename;reflexivity. Qed.
Lemma output_subst P j v h x f : subst_formula f (output P j v h x)=output (subst_parameters f P) (subst_term f j) (subst_term f v) (subst_term f h) (subst_term f x).
Proof. unfold output;rewrite fact_subst;reflexivity. Qed.
Definition point P j k u t s d v h x:=Imp (offset P k d u v) (Imp (offset P (Succ k) d t h) (Imp (offset P k d s x) (output P j v h x))).
Definition range P j k u t s d:=alls 3 (offset_bound P)
 (point (up_parameters 3 P) (up 3 j) (up 3 k) (up 3 u) (up 3 t) (up 3 s) (up 3 d) (Var 2) (Var 1) (Var 0)).
Definition at_offset P j k u t s d:=Imp (Le d (source_bound P)) (range P j k u t s d).
Definition property P j k u t s:=at_offset (rename_parameters Datatypes.S P) (shift_term j) (shift_term k) (shift_term u) (shift_term t) (shift_term s) (Var 0).
Lemma point_bounded P j k u t s d v h x : bounded (point P j k u t s d v h x).
Proof. unfold point,offset,output;repeat apply bounded_imp;first [apply ArithmeticOffsetShiftProgram.fact_bounded|apply fact_bounded]. Qed.
Lemma range_bounded P j k u t s d : bounded (range P j k u t s d).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_bounded P j k u t s d : bounded (at_offset P j k u t s d).
Proof. apply bounded_imp;[constructor|apply range_bounded]. Qed.
Lemma point_rename P j k u t s d v h x f : rename_formula f (point P j k u t s d v h x)=point (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f d) (rename_term f v) (rename_term f h) (rename_term f x).
Proof. unfold point;cbn [rename_formula];rewrite !offset_rename,output_rename;reflexivity. Qed.
Lemma point_subst P j k u t s d v h x f : subst_formula f (point P j k u t s d v h x)=point (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f t) (subst_term f s) (subst_term f d) (subst_term f v) (subst_term f h) (subst_term f x).
Proof. unfold point;cbn [subst_formula];rewrite !offset_subst,output_subst;reflexivity. Qed.
Lemma range_rename P j k u t s d f : rename_formula f (range P j k u t s d)=range (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f d).
Proof. unfold range;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma range_subst P j k u t s d f : subst_formula f (range P j k u t s d)=range (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f t) (subst_term f s) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_rename P j k u t s d f : rename_formula f (at_offset P j k u t s d)=at_offset (rename_parameters f P) (rename_term f j) (rename_term f k) (rename_term f u) (rename_term f t) (rename_term f s) (rename_term f d).
Proof. unfold at_offset;cbn [rename_formula];rewrite range_rename;reflexivity. Qed.
Lemma at_subst P j k u t s d f : subst_formula f (at_offset P j k u t s d)=at_offset (subst_parameters f P) (subst_term f j) (subst_term f k) (subst_term f u) (subst_term f t) (subst_term f s) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_subst;reflexivity. Qed.

Lemma property_inst P j k u t s d : inst d (property P j k u t s)=at_offset P j k u t s d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma parameters_next P : subst_parameters next_subst (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S P.
Proof. unfold rename_parameters,subst_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply next_shift. Qed.
Lemma property_next P j k u t s : subst_formula next_subst (property P j k u t s)=
 at_offset (rename_parameters Datatypes.S P) (shift_term j) (shift_term k) (shift_term u) (shift_term t) (shift_term s) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,parameters_next,!next_shift;reflexivity. Qed.
Definition field G P k d t u i (HF:derives G (offset P k d t u)) : derives G (Le (nth i [k;d;t;u] Zero) (offset_bound P)).
Proof. apply reflects;exact (field_bound G (offset_table P) (Succ (offset_bound P)) Shift [k;d;t;u] i HF). Defined.
Definition use_range G P j k u t s d v h x (HP:derives G (range P j k u t s d))
 (HV:derives G (offset P k d u v)) (HH:derives G (offset P (Succ k) d t h)) (HT:derives G (offset P k d s x)) : derives G (output P j v h x).
Proof.
 pose (a:=fun z:nat=>match z with 0=>x|1=>h|_=>v end).
 assert (HA:forall z,z<3->derives G (Le (a z) (offset_bound P))).
 { intros [|[|[|z]]] Hz;try lia;[exact (field G P k d s x 3 HT)|exact (field G P (Succ k) d t h 3 HH)|exact (field G P k d u v 3 HV)]. }
 pose proof (assigned 3 G (offset_bound P) _ a HA HP) as H;rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term a] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H HV) HH) HT). Defined.

End ArithmeticOffsetSubstitutionSyntax.
