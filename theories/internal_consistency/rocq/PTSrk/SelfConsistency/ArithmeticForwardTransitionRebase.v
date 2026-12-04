(** Export the genuine forward witnesses to one new common carrier. Preserve target scope, both continuations and both actual normal steps while retaining the exact decrease. All model inclusions are proved from the literal certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardTransitionBounds ArithmeticForwardState ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticStandardProgram ArithmeticForwardTransitionInput ArithmeticForwardTransitionSyntax ArithmeticNormalStepScope ArithmeticStandardChainTransport ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier ArithmeticNormalizedProgram.
Module ArithmeticForwardTransitionRebase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardTransitionBounds.ArithmeticForwardTransitionBounds ArithmeticForwardTransitionInput.ArithmeticForwardTransitionInput.
Definition rebase G B R N H S X n t i c j u v U V Y R2 N2 H2 S2 s a b R3 N3 H3 S3 Q3 (HP:derives G (prepared B R N H S X n t i c j u v)) (HF:derives G (completed B n t i c v U V Y R2 N2 H2 S2 s a b)) (HM:derives G (ArithmeticStandardChainSyntax.common (target B) R3 N3 H3 S3)) (MQ:derives G (ArithmeticNormalStepProgram.model (target B) N3 (Succ (target B)) Q3)) : derives G (ArithmeticForwardTransitionSyntax.point B n t i c u R3 N3 H3 S3 Q3 s v a b).
Proof.
 pose proof (old_state G B R N H S X n t i c j u v HP) as HS0.
 pose proof (ArithmeticForwardState.models G (align B) R N H S n t i c j u HS0) as MC.
 pose proof (old_step_model G B R N H S X n t i c j u v HP) as MX.
 pose proof (old_step G B R N H S X n t i c j u v HP) as HX.
 pose proof (final_chain G B n t i c v U V Y R2 N2 H2 S2 s a b HF) as MF.
 pose proof (ArithmeticStandardChainSyntax.original G (align B) (align B) (align B) (align B) R N H S MC) as MR.
 pose proof (ArithmeticStandardChainSyntax.normal G (align B) (align B) (align B) (align B) R N H S MC) as MN.
 pose proof (ArithmeticStandardChainSyntax.original G (target B) (target B) (target B) (target B) R3 N3 H3 S3 HM) as MR3.
 pose proof (ArithmeticStandardChainSyntax.normal G (target B) (target B) (target B) (target B) R3 N3 H3 S3 HM) as MN3.
 unfold ArithmeticForwardTransitionSyntax.point;apply and_intro.
 - unfold ArithmeticForwardState.state;apply and_intro;[exact HM|].
   apply and_intro.
   + exact (ArithmeticNormalStepScope.preserve G (align B) R (align B) N (align B) X (target B) R3 n u v MR MN MX MR3 (scope_in_target G B) (ArithmeticForwardState.scope G (align B) R N H S n t i c j u HS0) HX).
   + apply and_intro.
     * exact (ArithmeticStandardChainTransport.standard_fact G (afinal B) (nfinal B) (hfinal B) (sfinal B) R2 N2 H2 S2 (target B) R3 N3 H3 S3 n s a c MF HM (final_covers G B) (normal_path G B n t i c v U V Y R2 N2 H2 S2 s a b HF)).
     * apply and_intro.
       -- exact (ArithmeticStandardChainTransport.standard_fact G (afinal B) (nfinal B) (hfinal B) (sfinal B) R2 N2 H2 S2 (target B) R3 N3 H3 S3 n s b v MF HM (final_covers G B) (other_path G B n t i c v U V Y R2 N2 H2 S2 s a b HF)).
       -- exact (ArithmeticStandardChainTransport.normal_fact G (align B) (align B) (align B) (align B) R N H S (target B) R3 N3 H3 S3 ArithmeticNormalizedProgram.Normal [n;c] MC HM (target_covers G B) (ArithmeticForwardState.normal_target G (align B) R N H S n t i c j u HS0)).
 - apply and_intro;[exact MQ|].
   apply and_intro.
   + eapply ArithmeticCountedModelCarrier.relative_fact.
     * apply middle_in_target.
     * apply successor_monotone,middle_in_target.
     * eapply ArithmeticRelativeModelCarrier.included_models;[apply middle_in_target|apply successor_monotone,middle_in_target| |exact (mid_normal G B n t i c v U V Y R2 N2 H2 S2 s a b HF)|exact MN3].
       eapply ArithmeticModelCarrier.original_included;[apply middle_in_target|exact (mid_original G B n t i c v U V Y R2 N2 H2 S2 s a b HF)|exact MR3].
     * exact (mid_step_model G B n t i c v U V Y R2 N2 H2 S2 s a b HF).
     * exact MQ.
     * exact (mid_step G B n t i c v U V Y R2 N2 H2 S2 s a b HF).
   + apply and_intro.
     * exact (ArithmeticStandardChainTransport.step_fact G (align B) (align B) (align B) (align B) R N H S (target B) R3 N3 H3 S3 (align B) X Q3 ArithmeticNormalStepProgram.Step [n;u;v] MC HM (target_covers G B) (align_in_target G B) MX MQ HX).
     * exact (decrease G B n t i c v U V Y R2 N2 H2 S2 s a b HF).
Defined.

End ArithmeticForwardTransitionRebase.
