(** Raw replacement of the literal beta redex: preserve both annotations and discarded shapes, construct the target substitution, and recover every required original scope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakOperations ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticRawReplacementFunctionality ArithmeticNormalizedProgram ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues.
Module ArithmeticRawWeakBetaValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax ArithmeticRawWeakOperations.ArithmeticRawWeakOperations.
Definition values_complete G P n k E ann body arg da du u a b f arg1 D0 ann1 body1 D
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HD:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P k ann))
 (HB:derives G (scoped P (Succ k) body))
 (HC:derives G (scoped P k arg))
 (HS:derives G (original P Substitute [Zero;arg;body;u]))
 (HU:derives G (scoped P k u))
 (HY:derives G (replaced P n E u b))
 (IP:derives G (ArithmeticRawReplacementNodeView.point AppNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E (binary TLam ann body) arg a f arg1 D0))
 (LP:derives G (ArithmeticRawReplacementNodeView.point LamNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E ann body f ann1 body1 D))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (output_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) as Harg.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ LP))) as Hmap.
 pose proof (and_left _ _ _ (and_right _ _ _ LP)) as Hann.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ LP))) as Hbody.
 assert (EN:derives G (Eq a (binary TApp (binary TLam ann1 body1) arg1))).
 { eapply ArithmeticEquality.transitivity;[eapply and_left;exact IP|apply binary_equal;[eapply and_left;exact LP|apply eq_reflexivity]]. }
 eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact EN|apply eq_reflexivity|].
 eapply ArithmeticWeakReadbackConstructors.beta;[exact (output_normalized G P HM)| | | | | | | |].
 - exact (auxiliary_fact G P NShape [da] HM HD).
 - exact (auxiliary_fact G P NShape [du] HM HE).
 - exact (replacement_scope G P n k E ann ann1 HM HEnv HA Hann).
 - exact (body_scope G P n k E D body body1 HM HEnv HB Hmap Hbody).
 - exact (replacement_scope G P n k E arg arg1 HM HEnv HC Harg).
 - exact (beta_substitution G P n k E D arg body u b body1 arg1 HM HEnv HC HB HS Hmap HY Hbody Harg).
 - exact (replacement_scope G P n k E u b HM HEnv HU HY).
 - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (output_bound P) n _ a b _ b EN (eq_reflexivity G b) HW).
Defined.

End ArithmeticRawWeakBetaValues.
