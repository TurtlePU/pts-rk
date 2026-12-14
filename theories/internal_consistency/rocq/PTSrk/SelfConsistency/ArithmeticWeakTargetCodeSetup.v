(** One source-count ceiling pays for every beta replacement argument.
    The fixed original/count models narrow to its actual count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedTermNodes ArithmeticTermNodesPositive ArithmeticProductComparison ArithmeticReplacementNodeAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNaturalTotality ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSyntax ArithmeticScopeViews ArithmeticRawExponentBudget.
From PTSrk.SelfConsistency Require Import ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticSubstitutionCodeEnvelope.
Module ArithmeticWeakTargetCodeSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticSubstitutionCodeSetup.ArithmeticSubstitutionCodeSetup.
Import ArithmeticSubstitutionCodeSyntax.ArithmeticSubstitutionCodeSyntax.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition models W R V T N H K S C:=And (ArithmeticSubstitutionCodeSetup.models W R N H K S C)
 (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)).
Lemma models_rename W R V T N H K S C f : rename_formula f (models W R V T N H K S C)=
 models (rename_term f W) (rename_term f R) (rename_term f V) (rename_term f T) (rename_term f N) (rename_term f H) (rename_term f K) (rename_term f S) (rename_term f C).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticSubstitutionCodeSetup.models_rename,ArithmeticNormalizedFacts.model_rename;reflexivity. Qed.
Definition raw_models G W R V T N H K S C (HM:derives G (models W R V T N H K S C)) : derives G (ArithmeticSubstitutionCodeSetup.models W R N H K S C).
Proof. exact (and_left _ _ _ HM). Defined.
Definition normalized_model G W R V T N H K S C (HM:derives G (models W R V T N H K S C)) : derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)).
Proof. exact (and_right _ _ _ HM). Defined.
Definition cost_monotone G K b S (HB:derives G (Le b S)) : derives G (Le (cost K b) (cost K S)).
Proof. apply ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.monotone;[apply ArithmeticAdditionOrder.right_monotone;exact HB|exact HB]. Defined.
Definition budget_monotone G K b S e i s (HB:derives G (Le b S)) (HI:derives G (Le i s)) : derives G (Le (budget K b e i) (budget K S e s)).
Proof. apply ArithmeticReplacementCodeBudget.monotone,ArithmeticProductComparison.monotone;[apply ArithmeticAdditionOrder.left_monotone,cost_monotone;exact HB|exact HI]. Defined.
Definition narrow G W R N H K S C b
 (HM:derives G (ArithmeticSubstitutionCodeSetup.models W R N H K S C))
 (HB:derives G (Le b S)) : derives G (ArithmeticSubstitutionCodeSetup.models W R N H K b C).
Proof.
 apply and_intro;[exact (syntax_model G W R N H K S C HM)|].
 apply and_intro;[exact (node_model G W R N H K S C HM)|].
 apply and_intro.
 - eapply transitive;[|exact (numeral_capacity G W R N H K S C HM)].
   apply ArithmeticExponentLaws.monotone,level_monotone,ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.right_monotone;exact HB.
 - apply and_intro;[exact (scope_capacity G W R N H K S C HM)|].
   eapply transitive;[apply query_monotone;[apply reflexive|exact HB]|exact (node_capacity G W R N H K S C HM)].
Defined.
End ArithmeticWeakTargetCodeSetup.
Print Assumptions ArithmeticWeakTargetCodeSetup.narrow.
