(** Construct all six helper tables internally. Only arithmetic input
    parameters are supplied. The envelope law is proved after construction,
    rather than used as a model-existence or operation-success premise. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticRawEnvelopeModelSyntax.
Module ArithmeticConstructedRawEnvelopes.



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
Import ArithmeticRawEnvelopeModelSyntax.ArithmeticRawEnvelopeModelSyntax.
Definition from_models G B K L C R T U H A Q
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (MT:derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))))
 (MU:derives G (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))))
 (MH:derives G (ArithmeticTermNodesProgram.model (node_limit B K L C) H))
 (MA:derives G (ArithmeticEnvironmentNodesProgram.model (list_limit B K L C) (node_limit B K L C) H A))
 (MQ:derives G (ArithmeticEnvironmentInvariantProgram.model Scope (raw_limit K L C) R (Succ (syntax_limit B K L C)) Q (Succ (raw_limit K L C))))
 (BR:derives G (Le R (storage B K L C)))
 (BT:derives G (Le T (storage B K L C)))
 (BU:derives G (Le U (storage B K L C)))
 (BH:derives G (Le H (storage B K L C)))
 (BA:derives G (Le A (storage B K L C)))
 (BQ:derives G (Le Q (storage B K L C)))
 : derives G (package B K L C).
Proof.
 eapply introduce;[exact BR|exact BT|exact BU|exact BH|exact BA|exact BQ|].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MT|].
 apply and_intro;[exact MU|].
 apply and_intro;[exact MH|].
 apply and_intro;[exact MA|].
 exact MQ.
Defined.
Definition after_a G B K L C R T U H A
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (MT:derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))))
 (MU:derives G (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))))
 (MH:derives G (ArithmeticTermNodesProgram.model (node_limit B K L C) H))
 (MA:derives G (ArithmeticEnvironmentNodesProgram.model (list_limit B K L C) (node_limit B K L C) H A))
 (BR:derives G (Le R (storage B K L C)))
 (BT:derives G (Le T (storage B K L C)))
 (BU:derives G (Le U (storage B K L C)))
 (BH:derives G (Le H (storage B K L C)))
 (BA:derives G (Le A (storage B K L C)))
 : derives G (package B K L C).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [rename_term] in PMT;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticRawReplacementProgram.model_rename in PMU;cbn [rename_term] in PMU;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH;cbn [rename_term] in PMH;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMH.
 pose proof (renaming _ _ Datatypes.S MA) as PMA;rewrite ArithmeticEnvironmentNodesProgram.model_rename in PMA;cbn [rename_term] in PMA;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMA.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite storage_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite storage_rename in PBU.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH.
 pose proof (renaming _ _ Datatypes.S BA) as PBA;cbn [rename_formula] in PBA;rewrite storage_rename in PBA.
 pose proof (ArithmeticEnvironmentInvariantProgram.exists_model G Scope (raw_limit K L C) R (Succ (syntax_limit B K L C)) (Succ (raw_limit K L C))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_models;[relax PMR|relax PMT|relax PMU|relax PMH|relax PMA|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|relax PBH|relax PBA|].
 eapply transitive;[eapply and_left;apply here|apply raw_storage].
Defined.
Definition after_h G B K L C R T U H
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (MT:derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))))
 (MU:derives G (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))))
 (MH:derives G (ArithmeticTermNodesProgram.model (node_limit B K L C) H))
 (BR:derives G (Le R (storage B K L C)))
 (BT:derives G (Le T (storage B K L C)))
 (BU:derives G (Le U (storage B K L C)))
 (BH:derives G (Le H (storage B K L C)))
 : derives G (package B K L C).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [rename_term] in PMT;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticRawReplacementProgram.model_rename in PMU;cbn [rename_term] in PMU;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite ArithmeticTermNodesProgram.model_rename in PMH;cbn [rename_term] in PMH;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMH.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite storage_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite storage_rename in PBU.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH.
 pose proof (ArithmeticEnvironmentNodesProgram.exists_model G (list_limit B K L C) (node_limit B K L C) H) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_a;[relax PMR|relax PMT|relax PMU|relax PMH|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|relax PBH|].
 eapply transitive;[eapply and_left;apply here|apply list_storage].
Defined.
Definition after_u G B K L C R T U
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (MT:derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))))
 (MU:derives G (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))))
 (BR:derives G (Le R (storage B K L C)))
 (BT:derives G (Le T (storage B K L C)))
 (BU:derives G (Le U (storage B K L C)))
 : derives G (package B K L C).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [rename_term] in PMT;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMT.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite ArithmeticRawReplacementProgram.model_rename in PMU;cbn [rename_term] in PMU;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMU.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite storage_rename in PBT.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;cbn [rename_formula] in PBU;rewrite storage_rename in PBU.
 pose proof (ArithmeticTermNodesProgram.exists_model G (node_limit B K L C)) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_h;[relax PMR|relax PMT|relax PMU|eapply and_right;apply here|relax PBR|relax PBT|relax PBU|].
 eapply transitive;[eapply and_left;apply here|apply node_storage].
Defined.
Definition after_t G B K L C R T
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (MT:derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))))
 (BR:derives G (Le R (storage B K L C)))
 (BT:derives G (Le T (storage B K L C)))
 : derives G (package B K L C).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite ArithmeticHereditaryFacts.model_rename in PMT;cbn [rename_term] in PMT;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMT.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula] in PBT;rewrite storage_rename in PBT.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (raw_limit K L C) R (Succ (syntax_limit B K L C)) (Succ (raw_limit K L C))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_u;[relax PMR|relax PMT|eapply and_right;apply here|relax PBR|relax PBT|].
 eapply transitive;[eapply and_left;apply here|apply raw_storage].
Defined.
Definition after_r G B K L C R
 (MR:derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))))
 (BR:derives G (Le R (storage B K L C)))
 : derives G (package B K L C).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite ArithmeticCheckerFacts.model_rename in PMR;cbn [rename_term] in PMR;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in PMR.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR.
 pose proof (ArithmeticHereditaryFacts.exists_model G (raw_limit K L C) R (Succ (syntax_limit B K L C)) (Succ (raw_limit K L C))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_t;[relax PMR|eapply and_right;apply here|relax PBR|].
 eapply transitive;[eapply and_left;apply here|apply raw_storage].
Defined.
Definition construct G B K L C
 : derives G (package B K L C).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (syntax_limit B K L C) (Succ (syntax_limit B K L C))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?raw_limit_rename,?syntax_limit_rename,?node_limit_rename,?list_limit_rename,?storage_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_r;[eapply and_right;apply here|].
 eapply transitive;[eapply and_left;apply here|apply syntax_storage].
Defined.
Definition universal : derives [] (All (All (All (All (package (Var 3) (Var 2) (Var 1) (Var 0)))))).
Proof. do 4 apply all_intro;apply construct. Defined.
End ArithmeticConstructedRawEnvelopes.
Print Assumptions ArithmeticConstructedRawEnvelopes.construct.
Print Assumptions ArithmeticConstructedRawEnvelopes.universal.
