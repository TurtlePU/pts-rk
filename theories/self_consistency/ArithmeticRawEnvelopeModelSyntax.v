(** Bounded witnesses for the actual six models and the derived general
    replacement envelope law. Each model certificate is retained literally. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax ArithmeticNumeralDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopedEnvironmentListSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup ArithmeticReplacementCodeSyntax ArithmeticReplacementCodeEnvelope
 ArithmeticInitialEnvironmentNodesSyntax ArithmeticScopedEnvironmentList ArithmeticFiniteSetActions ArithmeticMultiplicationOrder ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticRawEnvelopeCapacities ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments ArithmeticOriginalModelExistence.
Module ArithmeticRawEnvelopeModelSyntax.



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

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Import ArithmeticScopedEnvironmentListSyntax.ArithmeticScopedEnvironmentListSyntax.
Import ArithmeticRawEnvelopeCapacities.ArithmeticRawEnvelopeCapacities.

Lemma envelope_law_rename B K L C R T U H A f : rename_formula f (envelope_law B K L C R T U H A)=
 envelope_law (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f H) (rename_term f A).
Proof. unfold envelope_law;cbn [rename_formula];rewrite ArithmeticReplacementCodeSyntax.property_rename,instance_rename;reflexivity. Qed.
Lemma envelope_law_subst B K L C R T U H A f : subst_formula f (envelope_law B K L C R T U H A)=
 envelope_law (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f H) (subst_term f A).
Proof. unfold envelope_law,ArithmeticReplacementCodeSyntax.property;cbn [subst_formula].
 rewrite ArithmeticReplacementCodeSyntax.at_subst,parameters_lift,!lift_shift,instance_subst;reflexivity. Qed.
Definition point B K L C R T U H A Q:=And (models B K L C R T U H A Q) (envelope_law B K L C R T U H A).
Lemma point_rename B K L C R T U H A Q f : rename_formula f (point B K L C R T U H A Q)=point (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f H) (rename_term f A) (rename_term f Q).
Proof. unfold point;cbn [rename_formula];rewrite models_rename,envelope_law_rename;reflexivity. Qed.
Lemma point_subst B K L C R T U H A Q f : subst_formula f (point B K L C R T U H A Q)=point (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f H) (subst_term f A) (subst_term f Q).
Proof. unfold point;cbn [subst_formula];rewrite models_subst,envelope_law_subst;reflexivity. Qed.
Definition package B K L C:=exists_block 6 (storage B K L C)
 (point (up 6 B) (up 6 K) (up 6 L) (up 6 C) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma package_rename B K L C f : rename_formula f (package B K L C)=package (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold package;rewrite block_rename,point_rename,storage_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G B K L C R T U H A Q
 (BR:derives G (Le R (storage B K L C))) (BT:derives G (Le T (storage B K L C)))
 (BU:derives G (Le U (storage B K L C))) (BH:derives G (Le H (storage B K L C)))
 (BA:derives G (Le A (storage B K L C))) (BQ:derives G (Le Q (storage B K L C)))
 (HM:derives G (models B K L C R T U H A Q)) : derives G (package B K L C).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses _ 6 _ _ (fun z=>match z with 0=>Q|1=>A|2=>H|3=>U|4=>T|_=>R end)).
 - intros [|[|[|[|[|[|z]]]]]] Hz;try lia;assumption.
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
   apply and_intro;[exact HM|exact (laws G B K L C R T U H A Q HM)].
Defined.
End ArithmeticRawEnvelopeModelSyntax.
