(** Standardize after a target normal step inside the fixed pullback models. All source paths, scopes, steps and exact structural counts are exported from the original input certificates; no new model is introduced at recursive calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackInput ArithmeticPullbackBounds ArithmeticPullbackExport ArithmeticProgressEnlargement ArithmeticStandardProgressSetup ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardProgram ArithmeticAfterStep ArithmeticAfterStepSyntax ArithmeticAfterStepCarrier ArithmeticNormalStepProgram ArithmeticOriginalStepProgram.
Module ArithmeticPullbackAfter.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition source_standard G B R N H S f g K D Q U V L E h k X Y Z n t j u
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u)) : derives G (ArithmeticStandardProgram.fact (ArithmeticPullbackBounds.limit B) E n t j u).
Proof.

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply ArithmeticProgressEnlargement.standard;
 [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|].
 exact (ArithmeticStandardProgressSetup.standard_export G B R (Succ B) N H S K D Q n t j u MP HF).
Defined.
Definition final_standard G B R N H S f g K D Q U V L E h k X Y Z n t j u
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u)) : derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard (ArithmeticPullbackBounds.limit B)) (k 6) n t j u).
Proof. exact (ArithmeticAfterStepCarrier.standard_export G (ArithmeticPullbackBounds.limit B) U V L E h k n t j u (large G B R N H S f g K D Q U V L E h k X Y Z HM) (source_standard G B R N H S f g K D Q U V L E h k X Y Z n t j u HM HF)). Defined.
Definition normal G B R N H S f g K D Q U V L E h k X Y Z n u v
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HF:derives G (ArithmeticNormalStepProgram.fact B X ArithmeticNormalStepProgram.Step [n;u;v])) : derives G (ArithmeticOriginalStepProgram.fact (ArithmeticPullbackBounds.limit B) Z n u v).
Proof.

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply ArithmeticProgressEnlargement.original_step;
 [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|apply ArithmeticPullbackBounds.source_limit|exact (input_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (original_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact HF].
Defined.
Definition transport G B R N H S f g K D Q U V L E h k X Y Z n t j u v z
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HI:derives G (ArithmeticPullbackInput.inputs B R S X (f 22) n t j u v z)) : derives G (ArithmeticAfterStepSyntax.result (ArithmeticPullbackBounds.limit B) (k 6) n t v z j).
Proof.

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply ArithmeticAfterStep.transport;
 [exact MC|exact (original_step G B R N H S f g K D Q U V L E h k X Y Z HM)| | | |].
 - eapply ArithmeticProgressEnlargement.scope;
   [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|exact (ArithmeticPullbackInput.scope G B R S X (f 22) n t j u v z HI)].
 - exact (normal G B R N H S f g K D Q U V L E h k X Y Z n u v HM (ArithmeticPullbackInput.step G B R S X (f 22) n t j u v z HI)).
 - exact (source_standard G B R N H S f g K D Q U V L E h k X Y Z n t j u HM (ArithmeticPullbackInput.source G B R S X (f 22) n t j u v z HI)).
 - exact (ArithmeticPullbackExport.nodes G B R N H S f g (ArithmeticPullbackBounds.limit B) U V L E h k u z MB MC (ArithmeticPullbackBounds.seed_limit G B) (ArithmeticPullbackInput.size G B R S X (f 22) n t j u v z HI)).
Defined.

End ArithmeticPullbackAfter.
