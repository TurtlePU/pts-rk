(** The function case reuses the induction for the original function code and identifies both actual replacements of the unchanged argument by raw functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakOperations ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticRawReplacementFunctionality ArithmeticNormalizedProgram ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues.
Module ArithmeticRawWeakFunctionValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax ArithmeticRawWeakOperations.ArithmeticRawWeakOperations.
Definition values_complete G P n k E f u d g a b ff uu D0 gg vv D1
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HP:derives G (at_code P f))
 (HF:derives G (source P k f d g))
 (HS:derives G (scoped P k u))
 (IP:derives G (ArithmeticRawReplacementNodeView.point AppNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E f u a ff uu D0))
 (OP:derives G (ArithmeticRawReplacementNodeView.point AppNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E g u b gg vv D1))
 (HW:derives G (Le (query WeakTarget [n;a;unary SAppLeft d;b]) (output_bound P))) : derives G (output P n a (unary SAppLeft d) b).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ IP))) as Harg.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ OP))) as Harg2.
 assert (HE:derives G (Eq vv uu)).
 { exact (ArithmeticRawReplacementFunctionality.replacement_unique G (bound P) (bound P)
 (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) n E u vv uu (syntax_model G P HM) (raw_model G P HM) Harg2 Harg). }
 assert (EO:derives G (Eq b (binary TApp gg uu))).
 { eapply ArithmeticEquality.transitivity;[eapply and_left;exact OP|apply binary_equal;[apply eq_reflexivity|exact HE]]. }
 pose proof (and_left _ _ _ IP) as EI.
 eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact EI|exact EO|].
 eapply ArithmeticWeakReadbackConstructors.function;[exact (output_normalized G P HM)| | |].
 - eapply (use_at _ P);[exact HP|exact HEnv|exact HF|
     eapply and_left;eapply and_right;exact IP|eapply and_left;eapply and_right;exact OP].
 - exact (replacement_scope G P n k E u uu HM HEnv HS Harg).
 - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (output_bound P) n _ a b _ _ EI EO HW).
Defined.

End ArithmeticRawWeakFunctionValues.
