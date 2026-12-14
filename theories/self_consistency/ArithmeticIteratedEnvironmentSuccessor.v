(** Bounded append output with its source-dependent envelope and original scope of the summed length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendSyntax ArithmeticIteratedEnvironmentSetup ArithmeticWitnessAssignments ArithmeticEnvironmentAppendShiftSyntax ArithmeticOffsetEnvironmentSyntax ArithmeticIteratedEnvironmentSyntax ArithmeticIteratedEnvironmentIdentity ArithmeticOffsetEnvironmentTotality ArithmeticEnvironmentAppendTotality ArithmeticElementaryIdentitySyntax ArithmeticVariableListSyntax ArithmeticDomainDeductions ArithmeticLiftedEnvironmentSyntax ArithmeticHereditaryCarrier ArithmeticOffsetEnvironmentCoherence ArithmeticEnvironmentAppendShift ArithmeticCallBounds ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticEnvironmentAppendView ArithmeticIdentityEnvironmentViews ArithmeticIdentityEnvironmentFunctionality ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticIteratedEnvironmentSuccessorNodes.
Module ArithmeticIteratedEnvironmentSuccessor.
Import ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentShiftBounds.ArithmeticEnvironmentShiftBounds.
Import ArithmeticIteratedEnvironmentSetup.ArithmeticIteratedEnvironmentSetup.
Import ArithmeticIteratedEnvironmentSyntax.ArithmeticIteratedEnvironmentSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Import ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Import ArithmeticIteratedEnvironmentSuccessorSyntax.ArithmeticIteratedEnvironmentSuccessorSyntax ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning.
Definition after_first G P d E L H M I (HM:derives G (conditions P))
 (HF:derives G (point P d E L M I)) (HH:derives G (represented P (Succ d) E H)) : derives G (step P L H).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (completion_bound P) G _ HF) as PF;unfold raise in PF;rewrite point_rename in PF.
 unfold represented in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH].
 unfold raise;rewrite step_rename.
 eapply ArithmeticIteratedEnvironmentSuccessorNodes.from_parts;[relax PM| | | | | |].
 - eapply and_left;relax PF.
 - eapply and_left;eapply and_right;relax PF.
 - eapply and_right;eapply and_right;relax PF.
 - eapply and_left;apply here.
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition adjacent G P d E L H (HM:derives G (conditions P))
 (HF:derives G (represented P d E L)) (HH:derives G (represented P (Succ d) E H)) : derives G (step P L H).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (completion_bound P) G _ HH) as PH;unfold raise in PH;rewrite represented_rename in PH;cbn [rename_term] in PH.
 unfold represented in HF;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF].
 unfold raise;rewrite step_rename.
 eapply after_first;[relax PM|apply here|relax PH].
Defined.
End ArithmeticIteratedEnvironmentSuccessor.
Print Assumptions ArithmeticIteratedEnvironmentSuccessor.adjacent.
