(** Construct the actual structural source count and discharge fixed-model original-step standardization. The existing bounded Standard output package is reused; neither semantic coverage nor normalization is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedStepInput ArithmeticConstructedContractSyntax ArithmeticAfterStep ArithmeticStandardExtensionSetup ArithmeticStandardExtensionModels ArithmeticCountedModelSyntax ArithmeticCountedModelBounds ArithmeticModelCarrier ArithmeticTermNodesProgram ArithmeticTermNodesSyntax ArithmeticTermNodesTotality.
Module ArithmeticConstructedStepValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds ArithmeticConstructedStepInput.ArithmeticConstructedStepInput.
Definition prepared G B R N H S Q n start j s u f g (HI:derives G (inputs B R N H S Q n start j s u))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g)) : derives G (ArithmeticStandardExtensionSetup.models B R N H S f g).
Proof. unfold ArithmeticStandardExtensionSetup.models.
 apply and_intro;[exact (original_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (normal_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (head_model G B R N H S Q n start j s u HI)|].
 apply and_intro;[exact (standard_model G B R N H S Q n start j s u HI)|apply and_intro;assumption].
Defined.
Definition raw_scope G B R N H S Q n start j s u f (HI:derives G (inputs B R N H S Q n start j s u)) (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (fact (f 0) (Succ (raw B)) Scope [n;s]).
Proof. exact (ArithmeticModelCarrier.original_fact G B (raw B) R (f 0) Scope [n;s] (raw_source G B) (original_model G B R N H S Q n start j s u HI) (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) (scope G B R N H S Q n start j s u HI)). Defined.
Definition node_count G B R N H S Q n start j s u f (HI:derives G (inputs B R N H S Q n start j s u)) (HF:derives G (ArithmeticCountedModelSyntax.point B f)) : derives G (ArithmeticTermNodesSyntax.result (nodes B) (f 22) s).
Proof. exact (ArithmeticTermNodesTotality.total G (raw B) (f 0) (nodes B) (f 22) n s (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) HF) (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) HF) (reflexive G _) (raw_scope G B R N H S Q n start j s u f HI HF)). Defined.
Definition finish G B R N H S Q n start j s u f g z (HI:derives G (inputs B R N H S Q n start j s u))
 (HF:derives G (ArithmeticCountedModelSyntax.point B f)) (HG:derives G (ArithmeticStandardExtensionModels.point B f g))
 (HZ:derives G (ArithmeticTermNodesProgram.fact (nodes B) (f 22) s z)) : derives G (ArithmeticConstructedContractSyntax.package B n start j s u).
Proof.
 eapply (ArithmeticConstructedContractSyntax.introduce G B n start j s u (g 3) (g 4) (g 5) (g 6) (f 22) z).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 3 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 4 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 5 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.bound_at G B f g 6 ltac:(lia) HG).
 - exact (ArithmeticCountedModelSyntax.bound_at G B f 22 ltac:(lia) HF).
 - apply reflects;exact (field_bound G (f 22) (Succ (nodes B)) Context [s;z] 1 HZ).
 - unfold ArithmeticConstructedContractSyntax.point.
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) HG)|].
   apply and_intro;[exact (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) HF)|].
   apply and_intro;[exact HZ|].
   exact (ArithmeticAfterStep.transport G B R N H S f g Q s n start j u z (prepared G B R N H S Q n start j s u f g HI HF HG) (step_model G B R N H S Q n start j s u HI) (scope G B R N H S Q n start j s u HI) (step G B R N H S Q n start j s u HI) (source G B R N H S Q n start j s u HI) HZ).
Defined.

End ArithmeticConstructedStepValues.
