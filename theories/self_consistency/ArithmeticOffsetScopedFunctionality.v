(** Scoped offset uniqueness from constructed predecessor offsets and original Shift functionality. No duplicate syntax induction is needed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero ArithmeticShiftFunctionality.
Module ArithmeticOffsetScopedFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax.

Definition point P k t d u v:=Imp (offset P k d t u) (Imp (offset P k d t v) (Eq u v)).
Definition range P k t d:=alls 2 (offset_bound P) (point (up_parameters 2 P) (up 2 k) (up 2 t) (up 2 d) (Var 1) (Var 0)).
Definition at_offset P k t d:=Imp (Le d (source_bound P)) (range P k t d).
Definition property P k t:=at_offset (rename_parameters Datatypes.S P) (shift_term k) (shift_term t) (Var 0).
Lemma point_bounded P k t d u v : bounded (point P k t d u v).
Proof. unfold point,offset;do 2 (apply bounded_imp;[apply ArithmeticOffsetShiftProgram.fact_bounded|]);constructor. Qed.
Lemma at_bounded P k t d : bounded (at_offset P k t d).
Proof. apply bounded_imp;[constructor|apply alls_bounded,point_bounded]. Qed.
Lemma point_rename P k t d u v f : rename_formula f (point P k t d u v)=point (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f d) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite !offset_rename;reflexivity. Qed.
Lemma point_subst P k t d u v f : subst_formula f (point P k t d u v)=point (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f d) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite !offset_subst;reflexivity. Qed.
Lemma range_rename P k t d f : rename_formula f (range P k t d)=range (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f d).
Proof. unfold range;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma range_subst P k t d f : subst_formula f (range P k t d)=range (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold range;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma at_rename P k t d f : rename_formula f (at_offset P k t d)=at_offset (rename_parameters f P) (rename_term f k) (rename_term f t) (rename_term f d).
Proof. unfold at_offset;cbn [rename_formula];rewrite range_rename;reflexivity. Qed.
Lemma at_subst P k t d f : subst_formula f (at_offset P k t d)=at_offset (subst_parameters f P) (subst_term f k) (subst_term f t) (subst_term f d).
Proof. unfold at_offset;cbn [subst_formula];rewrite range_subst;reflexivity. Qed.

Lemma property_inst P k t d : inst d (property P k t)=at_offset P k t d.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_next P k t : subst_formula next_subst (property P k t)=
 at_offset (rename_parameters Datatypes.S P) (shift_term k) (shift_term t) (Succ (Var 0)).
Proof. unfold property;rewrite at_subst,ArithmeticOffsetSubstitutionSyntax.parameters_next,!next_shift;reflexivity. Qed.
Definition use_range G P k t d u v (HP:derives G (range P k t d)) (HU:derives G (offset P k d t u)) (HV:derives G (offset P k d t v)) : derives G (Eq u v).
Proof. pose (f:=fun z:nat=>match z with 0=>v|_=>u end).
 assert (HF:forall z,z<2->derives G (Le (f z) (offset_bound P))) by
 (intros [|[|z]] Hz;try lia;[exact (field G P k d t v 3 HV)|exact (field G P k d t u 3 HU)]).
 pose proof (assigned 2 G (offset_bound P) _ f HF HP) as H;rewrite point_subst,parameters_assign,!assign_up in H;cbn [subst_term f] in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ H HU) HV). Defined.
Definition zero_value G P k t u v (HM:derives G (conditions P))
 (HU:derives G (offset P k Zero t u)) (HV:derives G (offset P k Zero t v)) : derives G (Eq u v).
Proof. eapply ArithmeticEquality.transitivity;[exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) k t u (coherence_conditions G P HM) HU)|].
 apply symmetry;exact (ArithmeticOffsetShiftZero.zero_identity G (coherence P) k t v (coherence_conditions G P HM) HV). Defined.
Definition zero_range G P k t (HM:derives G (conditions P)) : derives G (range P k t Zero).
Proof. pose proof (push 2 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro;eapply zero_value;[relax PM|apply under,here|apply here]. Defined.
Definition successor_value G P n k d t u v (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P))) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (HU:derives G (offset P k (Succ d) t u)) (HV:derives G (offset P k (Succ d) t v)) : derives G (Eq u v).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite offset_rename in PU.
 pose proof (renaming _ _ Datatypes.S HV) as PV;rewrite offset_rename in PV.
 eapply ex_elim;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G P n k d t HM HD HK HS)|].
 unfold shift_formula;cbn [rename_formula].
 eapply ArithmeticShiftFunctionality.shift_unique;[exact (raw_source_model _ (rename_parameters Datatypes.S P) (under _ _ _ PM))| |];
 eapply ArithmeticOffsetShiftCoherence.adjacent;
 [exact (coherence_conditions _ (rename_parameters Datatypes.S P) (under _ _ _ PM))|eapply and_right;apply here|apply under;exact PU
 |exact (coherence_conditions _ (rename_parameters Datatypes.S P) (under _ _ _ PM))|eapply and_right;apply here|apply under;exact PV]. Defined.
Definition successor_range G P n k d t
 (HM:derives G (conditions P))
 (HD:derives G (Le d (source_bound P)))
 (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t])) : derives G (range P k t (Succ d)).
Proof.
 pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 (offset_bound P) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD.
 pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK.
 pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.

 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply successor_value;[relax PHM|relax PHD|relax PHK|relax PHS|apply under,here|apply here]. Defined.
Definition all_unique G P n k t (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t])) : derives G (All (property P k t)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;apply zero_range;apply under;exact HM|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map] in PS.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PM|apply forget_successor,here|relax PK|relax PS]. Defined.
Definition unique G P n k d t u v (HM:derives G (conditions P)) (HD:derives G (Le d (source_bound P))) (HK:derives G (Le k n))
 (HS:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;t]))
 (HU:derives G (offset P k d t u)) (HV:derives G (offset P k d t v)) : derives G (Eq u v).
Proof. pose proof (all_elim G _ d (all_unique G P n k t HM HK HS)) as H;rewrite property_inst in H.
 exact (use_range G P k t d u v (imp_elim _ _ _ H HD) HU HV). Defined.

End ArithmeticOffsetScopedFunctionality.
