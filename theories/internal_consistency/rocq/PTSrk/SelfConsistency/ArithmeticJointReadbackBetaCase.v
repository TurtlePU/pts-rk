(** Identity environments retain scope, exact entry counts and small-mass readbacks. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticTermNodesRecovery.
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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRaw ArithmeticUniformRawWeak
 ArithmeticUniformRawWeakSyntax ArithmeticCountedModelSyntax ArithmeticNumeralDeductions ArithmeticCertificateMassBinaryView.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackExpansion ArithmeticTermNodesViews
 ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticRawExponentBudget ArithmeticReadbackMassLinear.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackStructural ArithmeticJointReadbackReplacementExpansion.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesPreservation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBinderResources ArithmeticReadbackSupportShiftSetup ArithmeticReadbackSupportShift ArithmeticReadbackSupportLift ArithmeticEnvironmentMapScope ArithmeticReadbackConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentitySyntax ArithmeticJointReadbackBinderSupport ArithmeticJointReadbackBinderInputs ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentityValues ArithmeticJointReadbackIdentity ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaEnvironment ArithmeticQuoteSlack ArithmeticRawSingleSubstitution ArithmeticHereditaryCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaPreparation.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaInputs ArithmeticJointReadbackBetaResult.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaCore ArithmeticJointReadbackBetaView ArithmeticPushEnvironmentViews ArithmeticJointReadbackBinderRead.
Module ArithmeticJointReadbackBetaCase.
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

Import ArithmeticJointReadbackRaw.ArithmeticJointReadbackRaw.

Import ArithmeticJointReadbackExpansion.ArithmeticJointReadbackExpansion.

Import ArithmeticJointReadbackStructural.ArithmeticJointReadbackStructural.

Import ArithmeticJointReadbackBinderResources.ArithmeticJointReadbackBinderResources.
Import ArithmeticJointReadbackIdentitySyntax.ArithmeticJointReadbackIdentitySyntax.
Import ArithmeticJointReadbackBetaEnvironment.ArithmeticJointReadbackBetaEnvironment.
Import ArithmeticJointReadbackBetaPreparation.ArithmeticJointReadbackBetaPreparation.
Import ArithmeticJointReadbackBetaInputs.ArithmeticJointReadbackBetaInputs.
Definition with_identity G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 wr F I
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (HW:derives G (Le (Succ wr) w))
 (HP:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.Push [Zero;n;U;F]))
 (WF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r0;n;F;B;v] wr))
 (PV:derives G (ArithmeticPushEnvironmentViews.base (source_table P) (Succ (source_bound P)) n U I F)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (and_left _ _ _ PV) as EF.
 eapply ArithmeticJointReadbackBetaCore.from_components;
 [exact HM|exact IH|exact HB|exact HI|exact HW|exact BA|exact BB|exact RT|exact RD|exact (and_right _ _ _ PV)| |].
 - eapply left_equality;[exact EF|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Push) [Zero;n;U;F] 3 HP).
 - eapply ArithmeticFactTransport.transport;[|exact WF].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EF|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]]].
Defined.
Definition from_push G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 wr F
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (HW:derives G (Le (Succ wr) w))
 (HP:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.Push [Zero;n;U;F]))
 (WF:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r0;n;F;B;v] wr)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (ArithmeticPushEnvironmentViews.base_view G (source_bound P) (syntax_table P) (Succ (syntax_bound P)) (source_table P) n U F (source_model G P HM) HP) as PV.
 pose proof (push 1 (source_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM;try cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 1 (source_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,ArithmeticJointReadbackSyntax.property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH;try cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH.
 pose proof (push 1 (source_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB;try cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB.
 pose proof (push 1 (source_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI;try cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (push 1 (source_bound P) G _ BA) as PBA;unfold ArithmeticQuantifierBlocks.raise in PBA;cbn [rename_formula] in PBA;try rewrite !binary_rename in PBA;try rewrite !bound_rename in PBA;try cbn [map rename_term] in PBA;try rewrite !binary_rename in PBA.
 pose proof (push 1 (source_bound P) G _ BB) as PBB;unfold ArithmeticQuantifierBlocks.raise in PBB;cbn [rename_formula] in PBB;try rewrite !binary_rename in PBB;try rewrite !bound_rename in PBB;try cbn [map rename_term] in PBB;try rewrite !binary_rename in PBB.
 pose proof (push 1 (source_bound P) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT;try cbn [map rename_term] in PRT;try rewrite !binary_rename in PRT.
 pose proof (push 1 (source_bound P) G _ RD) as PRD;unfold ArithmeticQuantifierBlocks.raise in PRD;rewrite read_rename in PRD;try rewrite !binary_rename in PRD;try rewrite !bound_rename in PRD;try cbn [map rename_term] in PRD;try rewrite !binary_rename in PRD.
 pose proof (push 1 (source_bound P) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula] in PHW;try rewrite !binary_rename in PHW;try rewrite !bound_rename in PHW;try cbn [map rename_term] in PHW;try rewrite !binary_rename in PHW.
 pose proof (push 1 (source_bound P) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite ArithmeticHereditaryFacts.fact_rename in PHP;try rewrite !binary_rename in PHP;try rewrite !bound_rename in PHP;try cbn [map rename_term] in PHP;try rewrite !binary_rename in PHP.
 pose proof (push 1 (source_bound P) G _ WF) as PWF;unfold ArithmeticQuantifierBlocks.raise in PWF;rewrite worked_rename in PWF;try rewrite !binary_rename in PWF;try rewrite !bound_rename in PWF;try cbn [map rename_term] in PWF;try rewrite !binary_rename in PWF.
 unfold ArithmeticPushEnvironmentViews.base_result in PV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact PV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,!binary_rename,bound_rename.
 eapply with_identity;[relax PHM|relax PIH|relax PHB|relax PHI|relax PBA|relax PBB|relax PRT|relax PRD|relax PHW|relax PHP|relax PWF|apply here].
Defined.
Definition from_sub G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 ws F wr
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (EW:derives G (Eq (Succ ws) w))
 (SV:derives G (ArithmeticJointReadbackBetaView.sub_value P r0 n B U v ws F wr)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 eapply from_push;[exact HM|exact IH|exact HB|exact HI|exact BA|exact BB|exact RT|exact RD| |exact (and_left _ _ _ (and_right _ _ _ SV))|exact (and_right _ _ _ (and_right _ _ _ SV))].
 eapply right_equality;[exact EW|apply successor_right].
 eapply left_equality;[apply symmetry;exact (and_left _ _ _ SV)|apply reflexive].
Defined.
Definition from_apply G P h r n t b ct cb A B u du U v w l s q a e sa sb r0 ws
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (BA:derives G (Le sa s)) (BB:derives G (Le sb s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb))
 (AV:derives G (ArithmeticJointReadbackBetaView.apply_value P r n A B U v w r0 ws)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ AV)) as EW.
 pose proof (ArithmeticJointReadbackBetaView.sub_work G P r0 n B U v ws HM (and_right _ _ _ (and_right _ _ _ AV))) as SV.
 pose proof (push 2 (work_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM;try cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 2 (work_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,ArithmeticJointReadbackSyntax.property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH;try cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH.
 pose proof (push 2 (work_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB;try cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB.
 pose proof (push 2 (work_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI;try cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (push 2 (work_bound P) G _ BA) as PBA;unfold ArithmeticQuantifierBlocks.raise in PBA;cbn [rename_formula] in PBA;try rewrite !binary_rename in PBA;try rewrite !bound_rename in PBA;try cbn [map rename_term] in PBA;try rewrite !binary_rename in PBA.
 pose proof (push 2 (work_bound P) G _ BB) as PBB;unfold ArithmeticQuantifierBlocks.raise in PBB;cbn [rename_formula] in PBB;try rewrite !binary_rename in PBB;try rewrite !bound_rename in PBB;try cbn [map rename_term] in PBB;try rewrite !binary_rename in PBB.
 pose proof (push 2 (work_bound P) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT;try cbn [map rename_term] in PRT;try rewrite !binary_rename in PRT.
 pose proof (push 2 (work_bound P) G _ RD) as PRD;unfold ArithmeticQuantifierBlocks.raise in PRD;rewrite read_rename in PRD;try rewrite !binary_rename in PRD;try rewrite !bound_rename in PRD;try cbn [map rename_term] in PRD;try rewrite !binary_rename in PRD.
 pose proof (push 2 (work_bound P) G _ EW) as PEW;unfold ArithmeticQuantifierBlocks.raise in PEW;cbn [rename_formula] in PEW;try rewrite !binary_rename in PEW;try rewrite !bound_rename in PEW;try cbn [map rename_term] in PEW;try rewrite !binary_rename in PEW.
 unfold ArithmeticJointReadbackBetaView.sub_view in SV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact SV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,!binary_rename,bound_rename.
 eapply from_sub;[relax PHM|relax PIH|relax PHB|relax PHI|relax PBA|relax PBB|relax PRT|relax PRD|relax PEW|apply here].
Defined.
Definition from_masses G P h r n t b ct cb A B u du U v w l s q a e mu sa sb
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (HS:derives G (Le (ArithmeticReadbackMassConstructors.binary_mass mu sa sb) s))
 (RT:derives G (read P ArithmeticNormalizedProgram.ReadN n t ct A sa))
 (RD:derives G (read P ArithmeticNormalizedProgram.ReadN (Succ n) b cb B sb)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 assert (BA:derives G (Le sa s)).
 { eapply transitive;[|exact HS]. unfold ArithmeticReadbackMassConstructors.binary_mass.
   eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|apply ArithmeticReadbackMassConstructors.join_right]. }
 assert (BB:derives G (Le sb s)).
 { eapply transitive;[|exact HS]. unfold ArithmeticReadbackMassConstructors.binary_mass.
   eapply transitive;apply ArithmeticReadbackMassConstructors.join_right. }
 pose proof (ArithmeticJointReadbackBetaView.apply_work G P r n A B U v w HM
 (ArithmeticJointReadbackData.application_work G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI)) as AV.
 pose proof (push 2 (work_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM;try cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 2 (work_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,ArithmeticJointReadbackSyntax.property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH;try cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH.
 pose proof (push 2 (work_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB;try cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB.
 pose proof (push 2 (work_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI;try cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (push 2 (work_bound P) G _ BA) as PBA;unfold ArithmeticQuantifierBlocks.raise in PBA;cbn [rename_formula] in PBA;try rewrite !binary_rename in PBA;try rewrite !bound_rename in PBA;try cbn [map rename_term] in PBA;try rewrite !binary_rename in PBA.
 pose proof (push 2 (work_bound P) G _ BB) as PBB;unfold ArithmeticQuantifierBlocks.raise in PBB;cbn [rename_formula] in PBB;try rewrite !binary_rename in PBB;try rewrite !bound_rename in PBB;try cbn [map rename_term] in PBB;try rewrite !binary_rename in PBB.
 pose proof (push 2 (work_bound P) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite read_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT;try cbn [map rename_term] in PRT;try rewrite !binary_rename in PRT.
 pose proof (push 2 (work_bound P) G _ RD) as PRD;unfold ArithmeticQuantifierBlocks.raise in PRD;rewrite read_rename in PRD;try rewrite !binary_rename in PRD;try rewrite !bound_rename in PRD;try cbn [map rename_term] in PRD;try rewrite !binary_rename in PRD.
 unfold ArithmeticJointReadbackBetaView.apply_view in AV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact AV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,!binary_rename,bound_rename.
 eapply from_apply;[relax PHM|relax PIH|relax PHB|relax PHI|relax PBA|relax PBB|relax PRT|relax PRD|apply here].
Defined.
Definition from_reads G P h r n t b ct cb A B u du U v w l s q a e
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e))
 (RT:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;ct;A]))
 (RD:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [Succ n;b;cb;B])) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (ArithmeticCertificateMassBinaryView.binary_view G (carrier (mass_resource P)) (mass_table P)
 CAbstraction ct cb s (mass_model G P HM) (and_left _ _ _ (application_function G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI))) as MV.
 pose proof (push 3 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite !bound_rename in PHM;try cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 3 (carrier (mass_resource P)) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,ArithmeticJointReadbackSyntax.property_rename in PIH;try rewrite !binary_rename in PIH;try rewrite !bound_rename in PIH;try cbn [map rename_term] in PIH;try rewrite !binary_rename in PIH.
 pose proof (push 3 (carrier (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite !bound_rename in PHB;try cbn [map rename_term] in PHB;try rewrite !binary_rename in PHB.
 pose proof (push 3 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite application_rename in PHI;try rewrite !binary_rename in PHI;try rewrite !bound_rename in PHI;try cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (push 3 (carrier (mass_resource P)) G _ RT) as PRT;unfold ArithmeticQuantifierBlocks.raise in PRT;rewrite ArithmeticNormalizedFacts.fact_rename in PRT;try rewrite !binary_rename in PRT;try rewrite !bound_rename in PRT;try cbn [map rename_term] in PRT;try rewrite !binary_rename in PRT.
 pose proof (push 3 (carrier (mass_resource P)) G _ RD) as PRD;unfold ArithmeticQuantifierBlocks.raise in PRD;rewrite ArithmeticNormalizedFacts.fact_rename in PRD;try rewrite !binary_rename in PRD;try rewrite !bound_rename in PRD;try cbn [map rename_term] in PRD;try rewrite !binary_rename in PRD.
 unfold ArithmeticCertificateMassBinaryView.view in MV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact MV].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,!binary_rename,bound_rename.
 eapply from_masses;[relax PHM|relax PIH|relax PHB|relax PHI| | |].
 - eapply and_left;apply here.
 - apply and_intro;[eapply and_left;eapply and_right;eapply and_right;apply here|relax PRT].
 - apply and_intro;[eapply and_right;eapply and_right;eapply and_right;apply here|relax PRD].
Defined.
Definition application_beta G P h r n t b ct cb A B u du U v w l s q a e
 (HM:derives G (conditions P)) (IH:derives G (before (ArithmeticJointReadbackSyntax.property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (application P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e)) : derives G (result P n (binary TApp (binary TLam t b) u) v (bound l w s)).
Proof.
 pose proof (ArithmeticJointReadbackBinderRead.binder_read G P true n t b ct cb A B HM
 (and_right _ _ _ (application_function G P r n (binary TLam t b) (binary CAbstraction ct cb) (binary TLam A B) u du U v w l s q a e HI))) as RV.
 eapply from_reads;[exact HM|exact IH|exact HB|exact HI|exact (and_left _ _ _ RV)|exact (and_right _ _ _ RV)].
Defined.
End ArithmeticJointReadbackBetaCase.
Print Assumptions ArithmeticJointReadbackBetaCase.application_beta.
