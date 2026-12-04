(** Export exact counted progress continuations, source scopes and both normal-step graphs into one fixed enlarged source setup. All model inclusions follow from genuine least certificates and the stated numeric carrier bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressSetup ArithmeticStandardProgressBounds ArithmeticStandardExtensionSetup ArithmeticStandardProgram ArithmeticNormalStepProgram ArithmeticOriginalStepProgram ArithmeticNormalOriginal ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticCountedModelCarrier ArithmeticPositiveMonotonicity.
Module ArithmeticProgressEnlargement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.

Definition source_bound G B C (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C)) : derives G (Le B C).
Proof. eapply transitive;[apply ArithmeticStandardProgressBounds.source_cover|exact HB]. Defined.
Definition normal_included G B R N H S K D Q C U V L E f g
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C)) : derives G (included N V (Succ B)).
Proof.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (source_bound G B C HB)|apply successor_monotone;exact (source_bound G B C HB)| |
 exact (ArithmeticStandardProgressSetup.normal G B R (Succ B) N H S K D Q MP)|
 exact (ArithmeticStandardExtensionSetup.normal G C U V L E f g ME)].
 exact (ArithmeticModelCarrier.original_included G B C R U (source_bound G B C HB) MR (ArithmeticStandardExtensionSetup.original G C U V L E f g ME)).
Defined.
Definition head_included G B R N H S K D Q C U V L E f g
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C)) : derives G (included K L (Succ (ArithmeticStandardProgressBounds.limit B))).
Proof.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact HB|apply successor_monotone;exact (source_bound G B C HB)|exact (normal_included G B R N H S K D Q C U V L E f g MP MR ME HB)|
 exact (ArithmeticStandardProgressSetup.new_head G B R (Succ B) N H S K D Q MP)|
 exact (ArithmeticStandardExtensionSetup.head G C U V L E f g ME)].
Defined.
Definition standard G B R N H S K D Q C U V L E f g n t j u
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardProgressBounds.limit B) D n t j u)) : derives G (ArithmeticStandardProgram.fact C E n t j u).
Proof.
 eapply ArithmeticCountedModelCarrier.standard;[exact HB|exact HB|exact (head_included G B R N H S K D Q C U V L E f g MP MR ME HB)|
 exact (ArithmeticStandardProgressSetup.new_standard G B R (Succ B) N H S K D Q MP)|
 exact (ArithmeticStandardExtensionSetup.standard G C U V L E f g ME)|exact HF].
Defined.
Definition scope G B R N H S K D Q C U V L E f g n t
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HF:derives G (fact R (Succ B) Scope [n;t])) : derives G (fact U (Succ C) Scope [n;t]).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (source_bound G B C HB)|exact MR|exact (ArithmeticStandardExtensionSetup.original G C U V L E f g ME)|exact HF]. Defined.
Definition normal_step G B R N H S K D Q C U V L E f g W X Y op xs
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HW:derives G (Le W C))
 (MX:derives G (ArithmeticNormalStepProgram.model W N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Y))
 (HF:derives G (ArithmeticNormalStepProgram.fact W X op xs)) : derives G (ArithmeticNormalStepProgram.fact C Y op xs).
Proof. eapply ArithmeticCountedModelCarrier.relative_fact;[exact HW|apply successor_monotone;exact (source_bound G B C HB)|exact (normal_included G B R N H S K D Q C U V L E f g MP MR ME HB)|exact MX|exact MY|exact HF]. Defined.
Definition original_step G B R N H S K D Q C U V L E f g W X Y Z n t u
 (MP:derives G (ArithmeticStandardProgressSetup.models B R (Succ B) N H S K D Q))
 (MR:derives G (model B R (Succ B)))
 (ME:derives G (ArithmeticStandardExtensionSetup.models C U V L E f g))
 (HB:derives G (Le (ArithmeticStandardProgressBounds.limit B) C))
 (HW:derives G (Le W C))
 (MX:derives G (ArithmeticNormalStepProgram.model W N (Succ B) X))
 (MY:derives G (ArithmeticNormalStepProgram.model C V (Succ C) Y))
 (MZ:derives G (ArithmeticOriginalStepProgram.model C U (Succ C) Z))
 (HF:derives G (ArithmeticNormalStepProgram.fact W X ArithmeticNormalStepProgram.Step [n;t;u])) : derives G (ArithmeticOriginalStepProgram.fact C Z n t u).
Proof.
 eapply ArithmeticNormalOriginal.same_carrier;[exact (ArithmeticStandardExtensionSetup.normal G C U V L E f g ME)|exact MY|exact MZ|].
 exact (normal_step G B R N H S K D Q C U V L E f g W X Y ArithmeticNormalStepProgram.Step [n;t;u] MP MR ME HB HW MX MY HF).
Defined.

End ArithmeticProgressEnlargement.
