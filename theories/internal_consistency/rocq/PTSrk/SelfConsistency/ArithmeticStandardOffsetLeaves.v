(** Transport counted Standard leaves through actual offsets. The head source scope is derived from target scope, and both output leaf shapes come from original offset rules. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticOffsetVariableShape ArithmeticShiftVariableShape ArithmeticOffsetShiftCoherenceOperations.
Module ArithmeticStandardOffsetLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier.ArithmeticStandardOffsetCarrier.
Definition value G (variable:bool) P n e a j b c (HM:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (new_path_bound P) (new_path_table P) (Add n e) a j b))
 (HE:derives G (Eq b (unary (if variable then TVar else TSort) c)))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Add n e) a j b) (new_standard_bound P))) : derives G (output P n e a j b).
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
Definition leaf G (variable:bool) P n k e t j idx a b (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HD:derives G (Le e (src_bound P)))
 (HP:derives G (ArithmeticHeadPathProgram.fact (old_path_bound P) (old_path_table P) n t j (unary (if variable then TVar else TSort) idx)))
 (HS:derives G (scope P n (unary (if variable then TVar else TSort) idx)))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e (unary (if variable then TVar else TSort) idx) b))
 (HB:derives G (Le (ArithmeticStandardProgram.query (Add n e) a j b) (new_standard_bound P))) : derives G (output P n e a j b).
Proof.
 pose proof (head_transport G P n k e t j _ a b HM HK HD HP HS HI HO) as H.
 destruct variable.
 - pose proof (ArithmeticOffsetVariableShape.variable_view G (offset_bound P) (offset_syntax P) (offset_table P) k e idx b (offset_model G P HM) HO) as V.
   pose proof (push 1 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
   pose proof (push 1 (offset_bound P) G _ H) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.fact_rename in PH;cbn [rename_term] in PH.
   pose proof (push 1 (offset_bound P) G _ HB) as PB;unfold raise,ArithmeticStandardProgram.query in PB;cbn [rename_formula] in PB;rewrite invoke_rename in PB;cbn [map rename_term] in PB.
   unfold ArithmeticShiftVariableShape.result in V;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact V].
   unfold raise;rewrite output_rename.
   eapply (value _ true (up_parameters 1 P));[apply under;exact PM|apply under;exact PH|apply here|apply under;exact PB].
 - eapply (value _ false);[exact HM|exact H| |exact HB].
   exact (ArithmeticOffsetShiftCoherenceOperations.sort_value G (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e idx b (offset_model G P HM) HO).
Defined.

End ArithmeticStandardOffsetLeaves.
