(** Eliminate both actual environment maps and preserve the same stored entry budget. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticFixedEnvironmentReadbackSetup ArithmeticFixedEnvironmentReadbackSyntax ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticReadbackShiftSetup ArithmeticFixedEnvironmentReadbackValues.
Module ArithmeticFixedEnvironmentReadbackNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFixedEnvironmentReadbackSetup.ArithmeticFixedEnvironmentReadbackSetup ArithmeticFixedEnvironmentReadbackSyntax.ArithmeticFixedEnvironmentReadbackSyntax.
Definition with_source G P n E F b a v c VX Y EX x
 (HM:derives G (conditions P))
 (HP:derives G (at_code P E))
 (HS:derives G (source_reads P n E F b))
 (HR:derives G (source_read P n a c v))
 (HC:derives G (Le c b))
 (IX:derives G (ArithmeticEnvironmentShiftView.point (base_table P) (Succ (base_bound P)) (map_table P) (Succ (map_bound P)) E a VX EX x))
 (HY:derives G (mapped P (binary GExtend F v) Y))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) VX Y b) (output_bound P))) (HO:derives G (post P n b VX Y)) : derives G (output_reads P (Succ n) VX Y b).
Proof.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) F v Y (map_model G P HM) HY) as HT.
 pose proof (push 2 (map_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM;rewrite ?binary_rename in PHM.
 pose proof (push 2 (map_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP;cbn [rename_term map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (push 2 (map_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite source_reads_rename in PHS;cbn [rename_term map] in PHS;rewrite ?binary_rename in PHS.
 pose proof (push 2 (map_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite source_read_rename in PHR;cbn [rename_term map] in PHR;rewrite ?binary_rename in PHR.
 pose proof (push 2 (map_bound P) G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;cbn [rename_term map] in PHC;rewrite ?binary_rename in PHC.
 pose proof (push 2 (map_bound P) G _ IX) as PIX;unfold raise in PIX;rewrite ArithmeticEnvironmentShiftView.point_rename in PIX;cbn [rename_term map] in PIX;rewrite ?binary_rename in PIX.
 pose proof (push 2 (map_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,output_bound_rename in PHW;cbn [rename_term map] in PHW;rewrite ?binary_rename in PHW.

 pose proof (push 2 (map_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite post_rename in PHO.
 unfold ArithmeticEnvironmentShiftView.result in HT;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HT].
 unfold raise;rewrite output_reads_rename;cbn [rename_term].
 eapply (ArithmeticFixedEnvironmentReadbackValues.values _ (up_parameters 2 P));[relax PHM|relax PHP|relax PHS|relax PHR|relax PHC|relax PIX|apply here|relax PHW|relax PHO].
Defined.
Definition extension G P n E F b a v c VX Y
 (HM:derives G (conditions P))
 (HP:derives G (at_code P E))
 (HS:derives G (source_reads P n E F b))
 (HR:derives G (source_read P n a c v))
 (HC:derives G (Le c b))
 (HLeft:derives G (mapped P (binary GExtend E a) VX))
 (HY:derives G (mapped P (binary GExtend F v) Y))
 (HW:derives G (Le (ArithmeticEnvironmentReadbackProgram.query (Succ n) VX Y b) (output_bound P))) (HO:derives G (post P n b VX Y)) : derives G (output_reads P (Succ n) VX Y b).
Proof.
 pose proof (ArithmeticEnvironmentShiftView.node_view G (map_bound P) (base_table P) (Succ (base_bound P)) (map_table P) E a VX (map_model G P HM) HLeft) as HT.
 pose proof (push 2 (map_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [rename_term map] in PHM;rewrite ?binary_rename in PHM.
 pose proof (push 2 (map_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite at_rename in PHP;cbn [rename_term map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (push 2 (map_bound P) G _ HS) as PHS;unfold raise in PHS;rewrite source_reads_rename in PHS;cbn [rename_term map] in PHS;rewrite ?binary_rename in PHS.
 pose proof (push 2 (map_bound P) G _ HR) as PHR;unfold raise in PHR;rewrite source_read_rename in PHR;cbn [rename_term map] in PHR;rewrite ?binary_rename in PHR.
 pose proof (push 2 (map_bound P) G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;cbn [rename_term map] in PHC;rewrite ?binary_rename in PHC.
 pose proof (push 2 (map_bound P) G _ HY) as PHY;unfold raise in PHY;rewrite mapped_rename in PHY;cbn [rename_term map] in PHY;rewrite ?binary_rename in PHY.
 pose proof (push 2 (map_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;rewrite ArithmeticEnvironmentReadbackProgram.query_rename,output_bound_rename in PHW;cbn [rename_term map] in PHW;rewrite ?binary_rename in PHW.

 pose proof (push 2 (map_bound P) G _ HO) as PHO;unfold raise in PHO;rewrite post_rename in PHO.
 unfold ArithmeticEnvironmentShiftView.result in HT;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HT].
 unfold raise;rewrite output_reads_rename;cbn [rename_term].
 eapply (with_source _ (up_parameters 2 P));[relax PHM|relax PHP|relax PHS|relax PHR|relax PHC|apply here|relax PHY|relax PHW|relax PHO].
Defined.

End ArithmeticFixedEnvironmentReadbackNodes.
