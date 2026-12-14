(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticMultiplicationOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesProgram.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticCertificateMassProgram ArithmeticReadbackMassCarrier ArithmeticReadbackMassQueries ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticBoundedBlockSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportSyntax
 ArithmeticReadbackSupportEntry ArithmeticHornProofs ArithmeticEnvironmentScopeCases ArithmeticEnvironmentLookupViews
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentLookupReconstruction
 ArithmeticHereditaryConstructors ArithmeticStructuralCallBounds ArithmeticCallSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackSupportProjection
 ArithmeticReadbackSupportEnvironment ArithmeticReadbackRecoveryBounds ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup ArithmeticReplacementCodeSetup ArithmeticSubstitutionCodeSetup ArithmeticReadbackRawReserve ArithmeticWorkerWorkProgram ArithmeticWorkerWorkFacts ArithmeticRawReplacementProgram ArithmeticWeakTargetNodesSyntax ArithmeticTermNodesBounds ArithmeticUniformRawReplacement ArithmeticRecoveredRawWeak ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree ArithmeticReadbackSupportAssembly ArithmeticReadbackMassResources ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesProgram ArithmeticReadbackRecursionFuel.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackSetup ArithmeticNaturalTotality ArithmeticReadbackFunctionSyntax ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackData ArithmeticStrongInduction.
From PTSrk.SelfConsistency Require Import ArithmeticCertificateMassPositive ArithmeticNumericSlack ArithmeticExponentLaws ArithmeticReadbackMassConstructors ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCountReserve ArithmeticReadbackStepReserve
 ArithmeticWeakTargetCodeSetup ArithmeticReadbackScopes ArithmeticReadbackScopeSyntax ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticWeakTargetCodeEnvelope ArithmeticJointReadbackAtomic ArithmeticReplacementCodeBudget.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackUpdates ArithmeticEnvironmentNodesMonotone
 ArithmeticUniformRawTransfer ArithmeticReplacementCodeEnvelope ArithmeticReplacementCodeSyntax
 ArithmeticReplacementCodeReserves ArithmeticShiftNodesSyntax ArithmeticReplacementNodesSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticSubstitutionModelRecovery ArithmeticShapeModelRecovery ArithmeticTermNodesRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackCapacities ArithmeticJointReadback ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackModelSyntax.
Module ArithmeticJointReadbackModels.
Import ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticReadbackMassCarrier.ArithmeticReadbackMassCarrier ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticWitnessAssignments.ArithmeticWitnessAssignments StructuralCodes.
Import ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticReadbackSupportSyntax.ArithmeticReadbackSupportSyntax.
Import ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Import ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup.
Import ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.
Import ArithmeticJointReadbackData.ArithmeticJointReadbackData.

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Import ArithmeticJointReadbackRanges.ArithmeticJointReadbackRanges.

Import ArithmeticJointReadbackUpdates.ArithmeticJointReadbackUpdates.

Import ArithmeticJointReadbackCapacities.ArithmeticJointReadbackCapacities.
Import ArithmeticJointReadbackModelSyntax.ArithmeticJointReadbackModelSyntax.
Definition from_rows G B V M D C K A E R H T S J Z U N L
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M))))
 (HJ:derives G (And (Le J (table_capacity D)) (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D))))
 (HZ:derives G (And (Le Z (table_capacity (map_size M K E))) (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E)))))
 (HU:derives G (And (Le U (table_capacity (map_size M K E))) (ArithmeticRawReplacementProgram.model (map_size M K E) R (Succ (original_size B M C K A E)) U (Succ (map_size M K E)))))
 (HN:derives G (And (Le N (table_capacity (count_size B V M C K A E))) (ArithmeticTermNodesProgram.model (count_size B V M C K A E) N)))
 (HL:derives G (And (Le L (table_capacity (list_size M K A E))) (ArithmeticEnvironmentNodesProgram.model (list_size M K A E) (count_size B V M C K A E) N L))) : derives G (package B V M D C K A E).
Proof.
 unfold package;eapply (ArithmeticWitnessAssignments.witnesses G 9 _ _ (fun i=>nth i [L;N;U;Z;J;S;T;H;R] Zero)).
 - intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] HI;try lia;cbn [nth].
   + eapply transitive;[exact (and_left _ _ _ HL)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HN)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HU)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HZ)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HJ)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HS)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HT)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HH)|unfold storage;pick_component].
   + eapply transitive;[exact (and_left _ _ _ HR)|unfold storage;pick_component].
 - rewrite models_subst,!assign_up;cbn [subst_term assign nth].
   apply and_intro;[exact (and_right _ _ _ HR)|].
   apply and_intro;[exact (and_right _ _ _ HH)|].
   apply and_intro;[exact (and_right _ _ _ HT)|].
   apply and_intro;[exact (and_right _ _ _ HS)|].
   apply and_intro;[exact (and_right _ _ _ HJ)|].
   apply and_intro;[exact (and_right _ _ _ HZ)|].
   apply and_intro;[exact (and_right _ _ _ HU)|].
   apply and_intro;[exact (and_right _ _ _ HN)|].
   apply and_intro;[exact (and_right _ _ _ HL)|].
   apply eq_reflexivity.
Defined.
Definition after_n G B V M D C K A E R H T S J Z U N
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M))))
 (HJ:derives G (And (Le J (table_capacity D)) (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D))))
 (HZ:derives G (And (Le Z (table_capacity (map_size M K E))) (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E)))))
 (HU:derives G (And (Le U (table_capacity (map_size M K E))) (ArithmeticRawReplacementProgram.model (map_size M K E) R (Succ (original_size B M C K A E)) U (Succ (map_size M K E)))))
 (HN:derives G (And (Le N (table_capacity (count_size B V M C K A E))) (ArithmeticTermNodesProgram.model (count_size B V M C K A E) N))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PS;cbn [rename_term] in PS;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PS.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticWorkerWorkFacts.model_rename,table_capacity_rename in PJ;cbn [rename_term] in PJ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PJ.
 pose proof (renaming _ _ Datatypes.S HZ) as PZ;cbn [rename_formula] in PZ;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PZ;cbn [rename_term] in PZ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PZ.
 pose proof (renaming _ _ Datatypes.S HU) as PU;cbn [rename_formula] in PU;rewrite ArithmeticRawReplacementProgram.model_rename,table_capacity_rename in PU;cbn [rename_term] in PU;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PU.
 pose proof (renaming _ _ Datatypes.S HN) as PN;cbn [rename_formula] in PN;rewrite ArithmeticTermNodesProgram.model_rename,table_capacity_rename in PN;cbn [rename_term] in PN;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PN.
 pose proof (ArithmeticEnvironmentNodesProgram.exists_model G (list_size M K A E) (count_size B V M C K A E) N) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply from_rows;[relax PR|relax PH|relax PT|relax PS|relax PJ|relax PZ|relax PU|relax PN|apply here].
Defined.
Definition after_u G B V M D C K A E R H T S J Z U
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M))))
 (HJ:derives G (And (Le J (table_capacity D)) (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D))))
 (HZ:derives G (And (Le Z (table_capacity (map_size M K E))) (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E)))))
 (HU:derives G (And (Le U (table_capacity (map_size M K E))) (ArithmeticRawReplacementProgram.model (map_size M K E) R (Succ (original_size B M C K A E)) U (Succ (map_size M K E))))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PS;cbn [rename_term] in PS;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PS.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticWorkerWorkFacts.model_rename,table_capacity_rename in PJ;cbn [rename_term] in PJ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PJ.
 pose proof (renaming _ _ Datatypes.S HZ) as PZ;cbn [rename_formula] in PZ;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PZ;cbn [rename_term] in PZ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PZ.
 pose proof (renaming _ _ Datatypes.S HU) as PU;cbn [rename_formula] in PU;rewrite ArithmeticRawReplacementProgram.model_rename,table_capacity_rename in PU;cbn [rename_term] in PU;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PU.
 pose proof (ArithmeticTermNodesProgram.exists_model G (count_size B V M C K A E)) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_n;[relax PR|relax PH|relax PT|relax PS|relax PJ|relax PZ|relax PU|apply here].
Defined.
Definition after_z G B V M D C K A E R H T S J Z
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M))))
 (HJ:derives G (And (Le J (table_capacity D)) (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D))))
 (HZ:derives G (And (Le Z (table_capacity (map_size M K E))) (ArithmeticHereditaryFacts.model (map_size M K E) R (Succ (original_size B M C K A E)) Z (Succ (map_size M K E))))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PS;cbn [rename_term] in PS;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PS.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticWorkerWorkFacts.model_rename,table_capacity_rename in PJ;cbn [rename_term] in PJ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PJ.
 pose proof (renaming _ _ Datatypes.S HZ) as PZ;cbn [rename_formula] in PZ;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PZ;cbn [rename_term] in PZ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PZ.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (map_size M K E) R (Succ (original_size B M C K A E)) (Succ (map_size M K E))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_u;[relax PR|relax PH|relax PT|relax PS|relax PJ|relax PZ|apply here].
Defined.
Definition after_j G B V M D C K A E R H T S J
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M))))
 (HJ:derives G (And (Le J (table_capacity D)) (ArithmeticWorkerWorkFacts.model D S (Succ M) J (Succ D)))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PS;cbn [rename_term] in PS;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PS.
 pose proof (renaming _ _ Datatypes.S HJ) as PJ;cbn [rename_formula] in PJ;rewrite ArithmeticWorkerWorkFacts.model_rename,table_capacity_rename in PJ;cbn [rename_term] in PJ;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PJ.
 pose proof (ArithmeticHereditaryFacts.exists_model G (map_size M K E) R (Succ (original_size B M C K A E)) (Succ (map_size M K E))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_z;[relax PR|relax PH|relax PT|relax PS|relax PJ|apply here].
Defined.
Definition after_s G B V M D C K A E R H T S
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E)))))
 (HS:derives G (And (Le S (table_capacity M)) (ArithmeticHereditaryFacts.model M R (Succ (original_size B M C K A E)) S (Succ M)))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (renaming _ _ Datatypes.S HS) as PS;cbn [rename_formula] in PS;rewrite ArithmeticHereditaryFacts.model_rename,table_capacity_rename in PS;cbn [rename_term] in PS;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PS.
 pose proof (ArithmeticWorkerWorkFacts.exists_model G D S (Succ M) (Succ D)) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_j;[relax PR|relax PH|relax PT|relax PS|apply here].
Defined.
Definition after_t G B V M D C K A E R H T
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H)))
 (HT:derives G (And (Le T (table_capacity (normal_size V C K E))) (ArithmeticNormalizedFacts.model (normal_size V C K E) R (Succ (original_size B M C K A E)) T (Succ (normal_size V C K E))))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (renaming _ _ Datatypes.S HT) as PT;cbn [rename_formula] in PT;rewrite ArithmeticNormalizedFacts.model_rename,table_capacity_rename in PT;cbn [rename_term] in PT;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PT.
 pose proof (ArithmeticHereditaryFacts.exists_model G M R (Succ (original_size B M C K A E)) (Succ M)) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_s;[relax PR|relax PH|relax PT|apply here].
Defined.
Definition after_h G B V M D C K A E R H
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E)))))
 (HH:derives G (And (Le H (table_capacity (carrier C))) (ArithmeticCertificateMassProgram.model (carrier C) H))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (renaming _ _ Datatypes.S HH) as PH;cbn [rename_formula] in PH;rewrite ArithmeticCertificateMassProgram.model_rename,table_capacity_rename in PH;cbn [rename_term] in PH;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PH.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (normal_size V C K E) R (Succ (original_size B M C K A E)) (Succ (normal_size V C K E))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_t;[relax PR|relax PH|apply here].
Defined.
Definition after_r G B V M D C K A E R
 (HR:derives G (And (Le R (table_capacity (original_size B M C K A E))) (ArithmeticCheckerFacts.model (original_size B M C K A E) R (Succ (original_size B M C K A E))))) : derives G (package B V M D C K A E).
Proof.
 pose proof (renaming _ _ Datatypes.S HR) as PR;cbn [rename_formula] in PR;rewrite ArithmeticCheckerFacts.model_rename,table_capacity_rename in PR;cbn [rename_term] in PR;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in PR.
 pose proof (ArithmeticCertificateMassProgram.exists_model G (carrier C)) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_h;[relax PR|apply here].
Defined.
Definition construct G B V M D C K A E
 : derives G (package B V M D C K A E).
Proof.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (original_size B M C K A E) (Succ (original_size B M C K A E))) as EX.
 unfold BEx,shift_term,ArithmeticFiniteSetActions.capacity in EX;cbn [rename_term] in EX;rewrite ?original_size_rename,?normal_size_rename,?map_size_rename,?count_size_rename,?list_size_rename,?ArithmeticReadbackMassCarrier.carrier_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite package_rename.
 eapply after_r;[apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 8 (package (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 8 apply all_intro;apply construct. Defined.
End ArithmeticJointReadbackModels.
Print Assumptions ArithmeticJointReadbackModels.construct.
Print Assumptions ArithmeticJointReadbackModels.universal.
