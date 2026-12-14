(** Offset transport in function position, using original argument scope and proved scoped offset uniqueness to identify the argument outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticOffsetShiftNodeView ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetFunctionValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier.

Definition values_complete G P n k e f u w g a b ff uu gg vv
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HL:derives G (Le e (src_bound P)))
 (HP:derives G (at_code P f))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
 (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
 (IP:derives G (ArithmeticOffsetShiftNodeView.point AppNode (offset_table P) (Succ (offset_bound P)) k e f u a ff uu))
 (OP:derives G (ArithmeticOffsetShiftNodeView.point AppNode (offset_table P) (Succ (offset_bound P)) k e g u b gg vv))
 (HW:derives G (Le (query WeakTarget [Add n e;a;unary SAppLeft w;b]) (out_aux_bound P))) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;unary SAppLeft w;b]).
Proof.
 assert (HE:derives G (Eq vv uu)).
 { eapply (unique _ P n k e u);[exact HM|exact HK|exact HL|exact HS|
     eapply and_right;eapply and_right;exact OP|eapply and_right;eapply and_right;exact IP]. }
 assert (HO:derives G (Eq b (binary TApp gg uu))).
 { eapply ArithmeticEquality.transitivity;[eapply and_left;exact OP|apply binary_equal;[apply eq_reflexivity|exact HE]]. }
 pose proof (and_left _ _ _ IP) as HI.
 eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact HI|exact HO|].
 eapply ArithmeticWeakReadbackConstructors.function;[exact (target_auxiliary G P HM)| | |].
 - eapply (use_at _ P);[exact HP|exact HK|exact HL|exact HF|
     eapply and_left;eapply and_right;exact IP|eapply and_left;eapply and_right;exact OP].
 - eapply (scope _ P);[exact HM|exact HK|exact HL|exact HS|eapply and_right;eapply and_right;exact IP].
 - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (out_aux_bound P) (Add n e) _ a b _ _ HI HO HW). Defined.

End ArithmeticWeakOffsetFunctionValues.
