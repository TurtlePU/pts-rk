(** Offset transport of the beta weak step, including its original annotation and literal descriptor. The target contractum is obtained from the proved offset/substitution square. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticOffsetShiftNodeView ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetBetaValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier.

Definition values_complete G P n k e ann body arg da du v a b f u aa bb
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HL:derives G (Le e (src_bound P)))
 (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
 (HA:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;ann]))
 (HB:derives G (fact (src_original P) (Succ (src_bound P)) Scope [Succ n;body]))
 (HC:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;arg]))
 (HS:derives G (fact (src_original P) (Succ (src_bound P)) Substitute [Zero;arg;body;v]))
 (HV:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;v]))
 (HY:derives G (shifted P k e v b))
 (IP:derives G (ArithmeticOffsetShiftNodeView.point AppNode (offset_table P) (Succ (offset_bound P)) k e (binary TLam ann body) arg a f u))
 (LP:derives G (ArithmeticOffsetShiftNodeView.point LamNode (offset_table P) (Succ (offset_bound P)) k e ann body f aa bb))
 (HW:derives G (Le (query WeakTarget [Add n e;a;binary SContract da du;b]) (out_aux_bound P))) :
 derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;binary SContract da du;b]).
Proof.
 assert (HX:derives G (Eq a (binary TApp (binary TLam aa bb) u))).
 { eapply ArithmeticEquality.transitivity;[eapply and_left;exact IP|apply binary_equal;[eapply and_left;exact LP|apply eq_reflexivity]]. }
 eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact HX|apply eq_reflexivity|].
 eapply ArithmeticWeakReadbackConstructors.beta;[exact (target_auxiliary G P HM)| | | | | | | |].
 - exact (auxiliary_fact G P NShape [da] HM HD).
 - exact (auxiliary_fact G P NShape [du] HM HE).
 - eapply (scope _ P);[exact HM|exact HK|exact HL|exact HA|eapply and_left;eapply and_right;exact LP].
 - eapply (body_scope _ P);[exact HM|exact HK|exact HL|exact HB|eapply and_right;eapply and_right;exact LP].
 - eapply (scope _ P);[exact HM|exact HK|exact HL|exact HC|eapply and_right;eapply and_right;exact IP].
 - eapply (substitute _ P);[exact HM|exact HK|exact HL|exact HC|exact HB|exact HV|exact HS|
     eapply and_right;eapply and_right;exact IP|eapply and_right;eapply and_right;exact LP|exact HY].
 - exact (scope G P n k e v b HM HK HL HV HY).
 - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (out_aux_bound P) (Add n e) _ a b _ b HX (eq_reflexivity G b) HW). Defined.

End ArithmeticWeakOffsetBetaValues.
