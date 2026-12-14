(** Extract the existing beta-ready certificate from the two literal Standard views. Annotation scope is derived backwards along its actual path; target scopes, substitution and structural count are retained exactly. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardExtensionSetup ArithmeticStandardContractSyntax ArithmeticStandardBetaInput ArithmeticStandardBetaContract ArithmeticStandardViews ArithmeticCountedSubstitutionModels.
Module ArithmeticStandardBetaViewInput.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition prepare G B R N H S f g n t j A c v b z funterm arg h0 jf l ann body hf d i
 (HM:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (HI:derives G (ArithmeticStandardContractSyntax.inputs B R S f n t j A c v b z))
 (HO:derives G (ArithmeticStandardViews.point AppNode B S B H n t j (binary TLam A c) v funterm arg h0 jf l))
 (HF:derives G (ArithmeticStandardViews.point LamNode B S B H n funterm jf A c ann body hf d i)) :
 derives G (ArithmeticStandardBetaInput.inputs B H S f n t funterm ann body arg c v h0 hf i l z b).
Proof.
 pose proof (ArithmeticStandardBetaContract.target_scopes G B R N H S f g n t j A c v b z HM HI) as SC.
 pose proof (and_left _ _ _ (and_right _ _ _ HF)) as PA.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HF))) as PB.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HO))) as PU.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HO))) as H0.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HF))) as H1.
 unfold ArithmeticStandardBetaInput.inputs.
 apply and_intro;[exact (ArithmeticCountedSubstitutionModels.source_scope G (ArithmeticStandardExtensionSetup.instance B R N H S f g) n ann d A (ArithmeticStandardExtensionSetup.counted_ready G B R N H S f g HM) PA (and_left _ _ _ SC))|].
 apply and_intro;[eapply and_left;eapply and_right;exact SC|].
 apply and_intro;[eapply and_right;eapply and_right;exact SC|].
 apply and_intro;[exact PB|apply and_intro;[exact PU|apply and_intro;[exact H0|apply and_intro;[exact H1|apply and_intro]]]].
 - exact (ArithmeticStandardContractSyntax.target_nodes G B R S f n t j A c v b z HI).
 - exact (ArithmeticStandardContractSyntax.target_substitution G B R S f n t j A c v b z HI).
Defined.

End ArithmeticStandardBetaViewInput.
