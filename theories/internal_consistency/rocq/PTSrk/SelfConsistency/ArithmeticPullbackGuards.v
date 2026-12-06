(** Derive every source application/normality guard needed by the zero-prefix child cases. General NonLambda reflection handles left target steps; atomic reflection handles first-child progress during a right target step; stopped first children transport the literal existing Normal certificate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPullbackSetup ArithmeticPullbackBounds ArithmeticPullbackJoin ArithmeticProgressEnlargement ArithmeticStandardProgressSetup ArithmeticStandardProgressBounds ArithmeticStandardExtensionSetup ArithmeticStandardProgram ArithmeticStandardNonLambda ArithmeticStandardAtomicSource ArithmeticCountedModelCarrier ArithmeticRelativeModelCarrier ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases.
Module ArithmeticPullbackGuards.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPullbackSetup.ArithmeticPullbackSetup.
Definition left G q B R N H S f g K D Q U V L E h k X Y Z n a i x
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HF:derives G (ArithmeticStandardProgram.fact B S n a i x))
 (HG:derives G (ArithmeticNormalStepProgram.left_guard q B X x)) : derives G (ArithmeticPullbackJoin.guard q true (ArithmeticPullbackBounds.limit B) V Y n a).
Proof. destruct q;[apply eq_reflexivity|apply eq_reflexivity|].

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply (ArithmeticProgressEnlargement.normal_step G B R N H S K D Q (ArithmeticPullbackBounds.limit B) U V L E h k (ArithmeticStandardProgressBounds.limit B) Q Y ArithmeticNormalStepProgram.NonLambda [a]);
 [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|apply ArithmeticPullbackBounds.progress_limit|exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|].
 eapply ArithmeticStandardNonLambda.source;[exact (ArithmeticStandardExtensionSetup.normal G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.head G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB)|exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact HF|].

 eapply ArithmeticCountedModelCarrier.relative_fact;
 [apply ArithmeticStandardProgressBounds.source_cover|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|exact (input_step G B R N H S f g K D Q U V L E h k X Y Z HM)|exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact HG].
Defined.
Definition atomic_left G q B R N H S f g K D Q U V L E h k X Y Z n a i x
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HF:derives G (ArithmeticStandardProgram.fact B S n a i x))
 (HG:derives G (ArithmeticNormalizedFacts.fact N (Succ B) (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q)) [n;x])) : derives G (ArithmeticPullbackJoin.guard q true (ArithmeticPullbackBounds.limit B) V Y n a).
Proof. destruct q;[apply eq_reflexivity|apply eq_reflexivity|].

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply (ArithmeticProgressEnlargement.normal_step G B R N H S K D Q (ArithmeticPullbackBounds.limit B) U V L E h k (ArithmeticStandardProgressBounds.limit B) Q Y ArithmeticNormalStepProgram.NonLambda [a]);
 [exact MP|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact MC|apply ArithmeticPullbackBounds.progress_limit|apply ArithmeticPullbackBounds.progress_limit|exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact (output_step G B R N H S f g K D Q U V L E h k X Y Z HM)|].
 eapply ArithmeticStandardAtomicSource.source;[exact (ArithmeticStandardExtensionSetup.normal G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.head G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.standard G B R N H S f g MB)|exact (ArithmeticStandardProgressSetup.normal_step G B R (Succ B) N H S K D Q MP)|exact HF|].
 exact HG.
Defined.
Definition right G q B R N H S f g K D Q U V L E h k X Y Z n a x
 (HM:derives G (models B R N H S f g K D Q U V L E h k X Y Z))
 (HG:derives G (ArithmeticNormalizedFacts.fact N (Succ B) (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q)) [n;x]))
 (HE:derives G (Eq a x)) : derives G (ArithmeticPullbackJoin.guard q false (ArithmeticPullbackBounds.limit B) V Y n a).
Proof.

 pose proof (small G B R N H S f g K D Q U V L E h k X Y Z HM) as MB.
 pose proof (progress G B R N H S f g K D Q U V L E h k X Y Z HM) as MP.
 pose proof (large G B R N H S f g K D Q U V L E h k X Y Z HM) as MC.

 eapply ArithmeticFactTransport.transport with (xs:=[n;x]);[split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]]|].
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [apply ArithmeticPullbackBounds.source_limit|apply ArithmeticPullbackBounds.source_limit|exact (ArithmeticStandardExtensionSetup.original G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.original G (ArithmeticPullbackBounds.limit B) U V L E h k MC)|exact (ArithmeticStandardExtensionSetup.normal G B R N H S f g MB)|exact (ArithmeticStandardExtensionSetup.normal G (ArithmeticPullbackBounds.limit B) U V L E h k MC)|exact HG].
Defined.

End ArithmeticPullbackGuards.
