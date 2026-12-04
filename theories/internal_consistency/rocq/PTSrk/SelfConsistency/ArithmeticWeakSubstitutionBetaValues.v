(** Beta reduction after original single substitution: the constructed interchange theorem supplies the actual target contractum, including both annotated lambda fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax ArithmeticWeakSubstitutionCarrier ArithmeticNormalizedProgram ArithmeticSubstitutionNodeView ArithmeticSubstitutionInterchange ArithmeticReadbackShiftNodeValues ArithmeticWeakReadbackConstructors.
Module ArithmeticWeakSubstitutionBetaValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax.ArithmeticWeakSubstitutionSyntax ArithmeticWeakSubstitutionCarrier.ArithmeticWeakSubstitutionCarrier.
Definition application_argument G R m k v f u a ff uu vb
 (IP:derives G (ArithmeticSubstitutionNodeView.point AppNode R m k v f u a ff uu vb)) : derives G (fact R m Substitute [k;v;u;uu]).
Proof.
 eapply transport;[|eapply and_right;eapply and_right;eapply and_right;exact IP].
 split;[apply eq_reflexivity|split;[apply symmetry;eapply and_left;eapply and_right;exact IP|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. Defined.
Definition values_complete G P n k v ann body arg da du u a b f arg1 va ann1 body1 v1
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HD:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (src_aux P) (Succ (src_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P (Succ n) ann)) (HB:derives G (scoped P (Succ (Succ n)) body))
 (HC:derives G (scoped P (Succ n) arg)) (HS:derives G (substituted P Zero arg body u))
 (HU:derives G (scoped P (Succ n) u)) (HY:derives G (substituted P k v u b))
 (IP:derives G (ArithmeticSubstitutionNodeView.point AppNode (src_original P) (Succ (src_bound P)) k v (binary TLam ann body) arg a f arg1 va))
 (LP:derives G (ArithmeticSubstitutionNodeView.point LamNode (src_original P) (Succ (src_bound P)) k v ann body f ann1 body1 v1))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (out_aux_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (application_argument G _ _ _ _ _ _ _ _ _ _ IP) as Harg.
 pose proof (and_left _ _ _ (and_right _ _ _ LP)) as Hlift.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ LP))) as Hann.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ LP))) as Hbody.
 assert (EN:derives G (Eq a (binary TApp (binary TLam ann1 body1) arg1))).
 { eapply ArithmeticEquality.transitivity;[eapply and_left;exact IP|apply binary_equal;[eapply and_left;exact LP|apply eq_reflexivity]]. }
 eapply ArithmeticReadbackShiftNodeValues.values_transport;[exact EN|apply eq_reflexivity|].
 eapply ArithmeticWeakReadbackConstructors.beta;[exact (target_auxiliary G P HM)| | | | | | | |].
 - exact (auxiliary_fact G P NShape [da] HM HD).
 - exact (auxiliary_fact G P NShape [du] HM HE).
 - exact (scope G P n k v ann ann1 HM HK HV HA Hann).
 - eapply (scope_with _ P);[exact HM|apply successor_monotone;exact HK| |exact HB|exact Hbody].
   eapply (lifted_scope _ P);[exact HM| |exact HV|exact Hlift].
   apply forget_successor,reflects;exact (field_bound G (src_original P) (Succ (src_bound P)) Scope [Succ (Succ n);body] 0 HB).
 - exact (scope G P n k v arg arg1 HM HK HV HC Harg).
 - exact (ArithmeticSubstitutionInterchange.source_interchange G (interchange_setup P) n Zero k arg v v1 body u b body1 arg1
     (interchange_conditions G P HM) (ArithmeticOrderDeductions.zero G k) HK HB HC HV HS HY Hlift Hbody Harg).
 - exact (scope G P n k v u b HM HK HV HU HY).
 - exact (ArithmeticReadbackShiftNodeValues.values_bound G WeakTarget (out_aux_bound P) n _ a b _ b EN (eq_reflexivity G b) HW).
Defined.

End ArithmeticWeakSubstitutionBetaValues.
