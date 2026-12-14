(** Derive all twenty-eight literal counted-substitution conditions from the forty actual constructed models and the four original source models. Every capacity is an EA deduction; no transport or normalization conclusion is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticCountedModelInstance ArithmeticRawSubstitutionStatic ArithmeticRawStaticModelSyntax ArithmeticRawStaticModels ArithmeticSubstitutionInterchangeSetup ArithmeticSubstitutionInterchangeModelSyntax ArithmeticSubstitutionInterchangeModels ArithmeticWeakSubstitutionSetup ArithmeticHeadSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticWeakOffsetSetup ArithmeticHeadOffsetSetup ArithmeticStandardOffsetSetup ArithmeticCountedSubstitutionSetup ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticCountedModelReady.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticCountedModelSyntax.ArithmeticCountedModelSyntax ArithmeticCountedModelInstance.ArithmeticCountedModelInstance.
Definition raw_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticRawSubstitutionStatic.static (ArithmeticRawStaticModelSyntax.instance (raw B) (f 0) (sub B) (f 1) (f 2) (f 3) (f 4) (f 5))).
Proof.
 eapply (ArithmeticRawStaticModels.ready G (raw B) (f 0) (sub B) (f 1) (f 2) (f 3) (f 4) (f 5));[exact (model_at G B f 0 ltac:(lia) HP)|apply reflexive|].
 unfold ArithmeticRawStaticModelSyntax.point.
 apply and_intro;[exact (model_at G B f 1 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 2 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 3 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 4 ltac:(lia) HP)|].
 exact (model_at G B f 5 ltac:(lia) HP).
Defined.
Definition compact_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticRawSubstitutionStatic.static (ArithmeticRawStaticModelSyntax.instance (completion B) (f 24) (compact B) (f 25) (f 26) (f 27) (f 28) (f 29))).
Proof.
 eapply (ArithmeticRawStaticModels.ready G (completion B) (f 24) (compact B) (f 25) (f 26) (f 27) (f 28) (f 29));[exact (model_at G B f 24 ltac:(lia) HP)|apply reflexive|].
 unfold ArithmeticRawStaticModelSyntax.point.
 apply and_intro;[exact (model_at G B f 25 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 26 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 27 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 28 ltac:(lia) HP)|].
 exact (model_at G B f 29 ltac:(lia) HP).
Defined.
Definition interchange_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticSubstitutionInterchangeSetup.conditions (interchange B f)).
Proof. eapply (ArithmeticSubstitutionInterchangeModels.ready G (sub B) (f 5) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19));[exact (model_at G B f 5 ltac:(lia) HP)|].
 unfold ArithmeticSubstitutionInterchangeModelSyntax.point.
 apply and_intro;[exact (model_at G B f 7 ltac:(lia) HP)|].
 apply and_intro.
 - unfold ArithmeticRawStaticModelSyntax.point.
 apply and_intro;[exact (model_at G B f 8 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 9 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 10 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 11 ltac:(lia) HP)|].
 exact (model_at G B f 12 ltac:(lia) HP).
 - apply and_intro;[exact (model_at G B f 13 ltac:(lia) HP)|].
   apply and_intro.
   + unfold ArithmeticRawStaticModelSyntax.point.
 apply and_intro;[exact (model_at G B f 14 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 15 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 16 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 17 ltac:(lia) HP)|].
 exact (model_at G B f 18 ltac:(lia) HP).
   + exact (model_at G B f 19 ltac:(lia) HP).
Defined.
Definition weak_head_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticWeakSubstitutionSetup.conditions (weak_head B f)).
Proof. unfold ArithmeticWeakSubstitutionSetup.conditions.
 apply and_intro;[exact (interchange_ready G B f HP)|].
 apply and_intro;[exact (model_at G B f 6 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 20 ltac:(lia) HP)|].
 apply reflexive.
Defined.
Definition head_ready G B R N f (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B))) (HP:derives G (point B f)) : derives G (ArithmeticHeadSubstitutionSetup.conditions (head B R N f)).
Proof. unfold ArithmeticHeadSubstitutionSetup.conditions.
 apply and_intro;[exact (weak_head_ready G B f HP)|].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MN|].
 apply and_intro;[exact (raw_ready G B f HP)|].
 exact (raw_scope G B).
Defined.
Definition coherence_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence B f)).
Proof. unfold ArithmeticOffsetShiftCoherenceSetup.conditions.
 apply and_intro;[exact (model_at G B f 1 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 2 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 24 ltac:(lia) HP)|].
 exact (completion_shift G B).
Defined.
Definition offset_sub_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticOffsetSubstitutionSetup.conditions (offset_sub B f)).
Proof. unfold ArithmeticOffsetSubstitutionSetup.conditions.
 apply and_intro;[exact (model_at G B f 0 ltac:(lia) HP)|].
 apply and_intro;[exact (coherence_ready G B f HP)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[exact (completion_scope G B)|].
 apply and_intro;[exact (compact_ready G B f HP)|].
 apply and_intro;[exact (model_at G B f 30 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 31 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 32 ltac:(lia) HP)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply reflexive.
Defined.
Definition weak_offset_ready G B f (HP:derives G (point B f)) : derives G (ArithmeticWeakOffsetSetup.conditions (weak_offset B f)).
Proof. unfold ArithmeticWeakOffsetSetup.conditions.
 apply and_intro;[exact (offset_sub_ready G B f HP)|].
 apply and_intro;[exact (model_at G B f 23 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 33 ltac:(lia) HP)|].
 apply reflexive.
Defined.
Definition head_offset_ready G B R N f (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B))) (HP:derives G (point B f)) : derives G (ArithmeticHeadOffsetSetup.conditions (head_offset B R N f)).
Proof. unfold ArithmeticHeadOffsetSetup.conditions.
 apply and_intro;[exact (weak_offset_ready G B f HP)|].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MN|].
 exact (raw_scope G B).
Defined.
Definition offset_ready G B R N H S f (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B))) (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H)) (MS:derives G (ArithmeticStandardProgram.model B H (Succ B) S)) (HP:derives G (point B f)) : derives G (ArithmeticStandardOffsetSetup.conditions (offset B R N H S f)).
Proof. unfold ArithmeticStandardOffsetSetup.conditions.
 apply and_intro;[exact (head_offset_ready G B R N f MR MN HP)|].
 apply and_intro;[exact MH|].
 apply and_intro;[exact MS|].
 apply and_intro;[exact (model_at G B f 34 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 35 ltac:(lia) HP)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[exact (raw_path_scope G B)|].
 apply and_intro;[exact (raw_weak_scope G B)|].
 apply eq_reflexivity.
Defined.
Definition ready G B R N H S f (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B))) (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H)) (MS:derives G (ArithmeticStandardProgram.model B H (Succ B) S)) (HP:derives G (point B f)) : derives G (ArithmeticCountedSubstitutionSetup.conditions (instance B R N H S f)).
Proof. unfold ArithmeticCountedSubstitutionSetup.conditions.
 apply and_intro;[exact (head_ready G B R N f MR MN HP)|].
 apply and_intro;[exact (offset_ready G B R N H S f MR MN MH MS HP)|].
 apply and_intro;[exact MH|].
 apply and_intro;[exact MS|].
 apply and_intro;[exact (model_at G B f 22 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 21 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 36 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 37 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 38 ltac:(lia) HP)|].
 apply and_intro;[exact (model_at G B f 39 ltac:(lia) HP)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[exact (raw_weak_scope G B)|].
 apply and_intro;[exact (raw_path_scope G B)|].
 apply and_intro;[exact (raw_source G B)|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[apply reflexive|].
 apply and_intro;[exact (common_head G B)|].
 apply and_intro;[exact (common_offset G B)|].
 apply and_intro;[exact (normal_head G B)|].
 apply and_intro;[exact (normal_offset G B)|].
 apply and_intro;[exact (path_head G B)|].
 apply and_intro;[exact (path_offset G B)|].
 apply and_intro;[exact (standard_offset G B)|].
 apply and_intro;[exact (path_limit G B)|].
 apply and_intro;[exact (standard_limit G B)|].
 apply and_intro;[exact (normal_fields G B)|].
 apply and_intro;[apply reflexive|].
 apply eq_reflexivity.
Defined.

End ArithmeticCountedModelReady.
