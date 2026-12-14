(** Rebuild the paired environment from its actual two map views. ReadbackShift transports each entry with the same certificate and bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticReadbackShiftSetup.
Module ArithmeticEnvironmentReadbackShiftValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentReadbackShiftSetup.ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax.ArithmeticEnvironmentReadbackShiftSyntax.
Definition values G P n E F b a v c VX Y EX x FY y
 (HM:derives G (conditions P))
 (HP:derives G (at_code P E))
 (HS:derives G (source_reads P n E F b))
 (HR:derives G (source_read P n a c v))
 (HC:derives G (Le c b))
 (IX:derives G (ArithmeticEnvironmentShiftView.point (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) (Succ (map_bound P)) E a VX EX x))
 (IY:derives G (ArithmeticEnvironmentShiftView.point (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) (Succ (map_bound P)) F v Y FY y))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) VX Y b) (output_bound P))) : derives G (output_reads P (Succ n) VX Y b).
Proof.
 pose proof (and_left _ _ _ IX) as EQX.
 pose proof (and_left _ _ _ IY) as EQY.
 eapply transport;[|eapply ArithmeticEnvironmentReadbackConstructors.extension;[exact (output_model G P HM)| | |exact HC|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EQX|split;[apply symmetry;exact EQY|split;[apply eq_reflexivity|exact tt]]]].
 - eapply use_at;[exact HP|exact HS|eapply and_left;eapply and_right;exact IX|eapply and_left;eapply and_right;exact IY].
 - eapply readback_shift;[exact HM|exact HR|eapply and_right;eapply and_right;exact IX|eapply and_right;eapply and_right;exact IY].
 - eapply left_equality;[apply call_equal|exact HW].
   split;[apply eq_reflexivity|split;[exact EQX|split;[exact EQY|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition empty G P n b VX Y (HM:derives G (conditions P))
 (HLeft:derives G (mapped P (atom GEmpty) VX)) (HY:derives G (mapped P (atom GEmpty) Y))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) VX Y b) (output_bound P))) :
 derives G (output_reads P (Succ n) VX Y b).
Proof.
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (map_bound P) (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) VX (map_model G P HM) HLeft) as EX.
 pose proof (ArithmeticEnvironmentShiftValues.empty_value G (map_bound P) (ArithmeticReadbackShiftSetup.shift_table (shift_setup P)) (Succ (ArithmeticReadbackShiftSetup.shift_bound (shift_setup P))) (map_table P) Y (map_model G P HM) HY) as EY.
 eapply transport;[|eapply ArithmeticEnvironmentReadbackConstructors.empty;[exact (output_model G P HM)|]].
 - split;[apply eq_reflexivity|split;[apply symmetry;exact EX|split;[apply symmetry;exact EY|split;[apply eq_reflexivity|exact tt]]]].
 - eapply left_equality;[apply call_equal|exact HW].
   split;[apply eq_reflexivity|split;[exact EX|split;[exact EY|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticEnvironmentReadbackShiftValues.
