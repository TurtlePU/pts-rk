(** Binder lifting of actual paired environment readbacks. Entry shifts preserve certificates; the fresh variable certificate is constructed by the original readback clauses. Its scope and numeric capacities remain explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax ArithmeticEnvironmentReadbackShift ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticReadbackShiftSetup ArithmeticReadbackConstructors ArithmeticNormalizedProgram ArithmeticScopeConstructors ArithmeticNumericConstructors ArithmeticStructuralCallBounds.
Module ArithmeticEnvironmentReadbackLift.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentReadbackShiftSetup.ArithmeticEnvironmentReadbackShiftSetup ArithmeticEnvironmentReadbackShiftSyntax.ArithmeticEnvironmentReadbackShiftSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds.

Definition fresh:=unary TVar Zero.
Definition certificate:=unary CVar (atom TVar).
Definition lifted E:=binary GExtend E fresh.
Definition lift_head G P n E F b a v
 (HE:derives G (source_reads P n E F b))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v)) :
 derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) (lifted a) (lifted v) b) (output_bound P)).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]]]].
 - apply successor_monotone;eapply transitive;[exact (source_field G P n E F b 0 HE)|eapply transitive;apply extend_right].
 - eapply transitive with (t:=binary GExtend (map_bound P) fresh).
   + apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (map_field G P E a 1 HA)|apply reflexive]].
   + apply successor_right,extend_left.
 - eapply transitive with (t:=binary GExtend (map_bound P) fresh).
   + apply pair_monotone;[apply reflexive|apply pair_monotone;[exact (map_field G P F v 1 HV)|apply reflexive]].
   + apply successor_right,extend_left.
 - eapply transitive;[exact (source_field G P n E F b 3 HE)|eapply transitive;[apply extend_right|apply successor_right,extend_right]].
Defined.
Definition fresh_readback G P n (HM:derives G (conditions P))
 (HS:derives G (fact (ArithmeticReadbackShiftSetup.out_original (shift_setup P))
   (Succ (ArithmeticReadbackShiftSetup.out_bound (shift_setup P))) Scope [Succ n;fresh]))
 (HA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [Succ n;fresh;atom TVar;fresh]) (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))))
 (HN:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Succ n;fresh;certificate;fresh]) (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P)))) :
 derives G (output_read P (Succ n) fresh certificate fresh).
Proof.
 pose proof (ArithmeticReadbackShiftSetup.target_auxiliary G (shift_setup P) (shift_conditions G P HM)) as MT.
 eapply ArithmeticReadbackConstructors.atomic;[exact MT| |exact HN].
 exact (ArithmeticReadbackConstructors.leaf G true _ _ _ _ (Succ n) Zero MT HS HA).
Defined.
Definition lift_reads G P E n F b a v
 (HM:derives G (conditions P)) (HE:derives G (source_reads P n E F b))
 (HA:derives G (mapped P E a)) (HV:derives G (mapped P F v))
 (HS:derives G (fact (ArithmeticReadbackShiftSetup.out_original (shift_setup P))
   (Succ (ArithmeticReadbackShiftSetup.out_bound (shift_setup P))) Scope [Succ n;fresh]))
 (BA:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [Succ n;fresh;atom TVar;fresh]) (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))))
 (BN:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [Succ n;fresh;certificate;fresh]) (ArithmeticReadbackShiftSetup.out_aux_bound (shift_setup P))))
 (BC:derives G (Le certificate b)) :
 derives G (output_reads P (Succ n) (lifted a) (lifted v) b).
Proof.
 eapply ArithmeticEnvironmentReadbackConstructors.extension;
 [exact (output_model G P HM)|exact (ArithmeticEnvironmentReadbackShift.shift_reads G P E n F b a v HM HE HA HV)|
 exact (fresh_readback G P n HM HS BA BN)|exact BC|exact (lift_head G P n E F b a v HE HA HV)].
Defined.

End ArithmeticEnvironmentReadbackLift.
