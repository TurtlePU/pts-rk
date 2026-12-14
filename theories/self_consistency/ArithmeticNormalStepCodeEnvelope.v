(** Every actual normal step satisfies the affine original-step code envelope.
    Its original-step model is constructed and eliminated internally. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSetup ArithmeticWeakTargetNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSyntax ArithmeticWeakTargetNodeValues.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeBeta ArithmeticOriginalStepCodeNodes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeSteps.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepProgram.
From PTSrk.SelfConsistency Require Import ArithmeticOriginalStepCodeEnvelope ArithmeticNormalStepProgram ArithmeticNormalOriginal.
Module ArithmeticNormalStepCodeEnvelope.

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
Import ArithmeticOriginalStepCodeSetup.ArithmeticOriginalStepCodeSetup.
Import ArithmeticOriginalStepCodeSyntax.ArithmeticOriginalStepCodeSyntax.
Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Import ArithmeticOriginalStepCodeSteps.ArithmeticOriginalStepCodeSteps.
Definition with_original G B R N T V Q C H K S A n t u s e Z
 (HM:derives G (ArithmeticSubstitutionCodeSetup.models B R C H K S A))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t s))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HK:derives G (Le (Add n s) K)) (HB:derives G (Le s S))
 (HC:derives G (Le (budget K S e s) A)) (HE:derives G (envelope e t))
 (MZ:derives G (ArithmeticOriginalStepProgram.model V R (Succ B) Z)) :
 derives G (result K S e s u).
Proof.
 eapply (ArithmeticOriginalStepCodeEnvelope.bound G B R V Z C H K S A t n u s e);
 [apply and_intro;[exact HM|exact MZ]|exact HT|exact HS| |exact HK|exact HB|exact HC|exact HE].
 exact (ArithmeticNormalOriginal.same_carrier G N R (Succ B) T V Q Z n t u MN MQ MZ HF).
Defined.
Definition bounded G B R N T V Q C H K S A n t u s e
 (HM:derives G (ArithmeticSubstitutionCodeSetup.models B R C H K S A))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V T (Succ N) Q))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t s))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HK:derives G (Le (Add n s) K)) (HB:derives G (Le s S))
 (HC:derives G (Le (budget K S e s) A)) (HE:derives G (envelope e t)) :
 derives G (result K S e s u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticSubstitutionCodeSetup.models_rename in PM.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite ArithmeticTermNodesProgram.fact_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;rewrite fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalStepProgram.fact_rename in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula rename_term] in PK.
 pose proof (renaming _ _ Datatypes.S HB) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite budget_rename in PC.
 pose proof (renaming _ _ Datatypes.S HE) as PE;rewrite envelope_rename in PE.
 eapply ex_elim;[exact (ArithmeticOriginalStepProgram.exists_model G V R (Succ B))|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_original _ (shift_term B) (shift_term R) (shift_term N) (shift_term T) (shift_term V)
 (shift_term Q) (shift_term C) (shift_term H) (shift_term K) (shift_term S) (shift_term A)
 (shift_term n) (shift_term t) (shift_term u) (shift_term s) (shift_term e) (Var 0));
 [relax PM|relax PN|relax PQ|relax PT|relax PS|relax PF|relax PK|relax PB|relax PC|relax PE|eapply and_right;apply here].
Defined.
End ArithmeticNormalStepCodeEnvelope.
Print Assumptions ArithmeticNormalStepCodeEnvelope.bounded.
