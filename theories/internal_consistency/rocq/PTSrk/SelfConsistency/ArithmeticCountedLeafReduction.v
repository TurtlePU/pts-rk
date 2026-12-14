(** Bounded counted reductions between two substitutions of the same leaf. Identity costs zero and a selected variable reuses the proved current replacement reduction with its original count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds ArithmeticCountedSubstitutionModels ArithmeticCountedReplacementOperations ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticOperationLeaves.
Module ArithmeticCountedLeafReduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticCountedStandardSyntax.ArithmeticCountedStandardSyntax ArithmeticCountedStandardBounds.ArithmeticCountedStandardBounds.

Definition result P n a b l:=BEx l (output (rename_parameters Datatypes.S P) (shift_term n) (shift_term a) (Var 0) (shift_term b)).
Lemma result_rename P n a b l f : rename_formula f (result P n a b l)=result (rename_parameters f P) (rename_term f n) (rename_term f a) (rename_term f b) (rename_term f l).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite output_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma result_subst P n a b l f : subst_formula f (result P n a b l)=result (subst_parameters f P) (subst_term f n) (subst_term f a) (subst_term f b) (subst_term f l).
Proof. unfold result,BEx;cbn [subst_formula subst_term];rewrite output_subst,parameters_lift,!lift_shift;reflexivity. Qed.
Definition introduce G P n a b l c (HB:derives G (Le c l)) (HF:derives G (output P n a c b)) : derives G (result P n a b l).
Proof. apply (ex_intro _ _ c);cbn [inst subst_formula subst_term replace_zero];rewrite output_subst,parameters_inst,!instantiate_shift_term;cbn [subst_term replace_zero];apply and_intro;[exact HB|exact HF]. Defined.
Definition value G (variable:bool) P n a j b c (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n a j b))
 (HE:derives G (Eq b (unary (if variable then TVar else TSort) c)))
 (HB:derives G (Le (ArithmeticStandardProgram.query n a j b) (standard_bound P))) : derives G (output P n a j b).
Proof.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|apply symmetry;exact HE|].
 destruct variable.
 - eapply ArithmeticStandardConstructors.variable;[exact (target_standard G P HM)| |].
   + eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HE|exact HP].
   + eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact HB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
 - eapply ArithmeticStandardConstructors.sort;[exact (target_standard G P HM)| |].
   + eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact HE|exact HP].
   + eapply left_equality;[apply ArithmeticFactTransport.call_equal|exact HB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HE|exact tt]]]].
Defined.
Definition identity G (variable:bool) P n a b idx l (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HA:derives G (Le a (sub_bound P))) (HB:derives G (Le b (sub_bound P)))
 (EA:derives G (Eq a (unary (if variable then TVar else TSort) idx)))
 (EB:derives G (Eq b (unary (if variable then TVar else TSort) idx))) : derives G (result P n a b l).
Proof.
 apply (introduce G P n a b l Zero);[apply ArithmeticOrderDeductions.zero|].
 eapply (value _ variable);[exact HM| |exact EB|eapply query_bound;[exact HM|exact HN|exact HA|apply ArithmeticOrderDeductions.zero|exact HB]].
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |].
 - eapply ArithmeticEquality.transitivity;[exact EA|apply symmetry;exact EB].
 - eapply ArithmeticHeadPathProgram.identity;[exact (target_path G P HM)|].
   eapply head_query_bound;[exact HM|exact HN|exact HA|apply ArithmeticOrderDeductions.zero|exact HA].
Defined.
Definition selected G P n u v l a b (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HV:derives G (replacement P n u v l)) (EA:derives G (Eq a u)) (EB:derives G (Eq b v)) : derives G (result P n a b l).
Proof.
 apply (introduce G P n a b l l);[apply reflexive|].
 eapply output_change;[apply eq_reflexivity|apply symmetry;exact EA|apply symmetry;exact EB|].
 exact (ArithmeticCountedReplacementOperations.reduction G P n u v l HM HN HV).
Defined.
Definition sort G P n k u v l idx a b (HM:derives G (conditions P)) (HN:derives G (Le n (old_standard_bound P)))
 (HI:derives G (substituted P k u (unary TSort idx) a)) (HO:derives G (substituted P k v (unary TSort idx) b)) : derives G (result P n a b l).
Proof.
 eapply (identity _ false);[exact HM|exact HN|exact (sub_bound_field G P k u _ a 3 HI)|exact (sub_bound_field G P k v _ b 3 HO)| |].
 - exact (ArithmeticOperationLeaves.substitution_sort_value G (sub_bound P) (sub_table P) (Succ (sub_bound P)) k u idx a (ArithmeticCountedSubstitutionModels.sub_model G P HM) HI).
 - exact (ArithmeticOperationLeaves.substitution_sort_value G (sub_bound P) (sub_table P) (Succ (sub_bound P)) k v idx b (ArithmeticCountedSubstitutionModels.sub_model G P HM) HO).
Defined.

End ArithmeticCountedLeafReduction.
