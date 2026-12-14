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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackBetaAssembly.
Module ArithmeticJointReadbackBetaResult.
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
Definition values G P l w s a e n t b u dt du A U N sa su wr sb x dx sx
 (HM:derives G (conditions P))
 (HC:derives G (common P l w s a e n n))
 (HP:derives G (Le (Succ Zero) s))
 (HW:derives G (Le (Succ wr) w))
 (HB:derives G (Le sb s))
 (DA:derives G (read P ArithmeticNormalizedProgram.ReadN n t dt A sa))
 (DU:derives G (read P ArithmeticNormalizedProgram.ReadN n u du U su))
 (BA:derives G (Le sa s))
 (BU:derives G (Le su (Exp l)))
 (ST:derives G (scope P n t))
 (SB:derives G (scope P (Succ n) b))
 (SU:derives G (scope P n u))
 (SX:derives G (scope P n x))
 (SS:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;u;b;x]))
 (ET:derives G (ArithmeticPairEnvelope.envelope e (binary TApp (binary TLam t b) u)))
 (BX:derives G (Le x (endpoint P)))
 (BN:derives G (Le N (endpoint P)))
 (DB:derives G (read P ArithmeticNormalizedProgram.ReadN n x dx N sx))
 (BS:derives G (Le sx (bound l wr sb))) : derives G (result P n (binary TApp (binary TLam t b) u) N (bound l w s)).
Proof.
 assert (BM:derives G (Le (ArithmeticReadbackMassLinear.beta_mass sa su sx) (bound l w s))).
 { eapply transitive;[eapply ArithmeticReadbackMassLinear.beta_bound;[exact (common_log_floor G P l w s a e n n HC)|exact HP|exact BA|exact BU|]|].
   - eapply transitive;[exact BS|apply bound_monotone;[apply reflexive|apply reflexive|exact HB]].
   - apply bound_monotone;[apply reflexive|exact HW|apply reflexive]. }
 eapply result_from_read;[exact HM|exact HC|exact BM|].
 eapply ArithmeticJointReadbackBetaAssembly.construct;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)|exact DA|exact DU|exact DB|exact ST|exact SB|exact SU|exact SX|exact SS| | | |exact BX|exact BN].
 - eapply transitive;[exact BM|exact (output_mass G P l w s a e n n HC)].
 - eapply transitive;[exact (target_context_bound G P l w s a e n n HC)|apply ArithmeticAdditionCancellation.extend_right].
 - exact (raw_bound G P l w s a e n n _ HC ET).
Defined.
Definition from_result G P l w s a e n t b u dt du A U N sa su wr sb x
 (HM:derives G (conditions P))
 (HC:derives G (common P l w s a e n n))
 (HP:derives G (Le (Succ Zero) s))
 (HW:derives G (Le (Succ wr) w))
 (HB:derives G (Le sb s))
 (DA:derives G (read P ArithmeticNormalizedProgram.ReadN n t dt A sa))
 (DU:derives G (read P ArithmeticNormalizedProgram.ReadN n u du U su))
 (BA:derives G (Le sa s))
 (BU:derives G (Le su (Exp l)))
 (ST:derives G (scope P n t))
 (SB:derives G (scope P (Succ n) b))
 (SU:derives G (scope P n u))
 (SX:derives G (scope P n x))
 (SS:derives G (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Substitute [Zero;u;b;x]))
 (ET:derives G (ArithmeticPairEnvelope.envelope e (binary TApp (binary TLam t b) u)))
 (BX:derives G (Le x (endpoint P)))
 (BN:derives G (Le N (endpoint P)))
 (HR:derives G (result P n x N (bound l wr sb))) : derives G (result P n (binary TApp (binary TLam t b) u) N (bound l w s)).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;try rewrite !binary_rename in PHM;try rewrite endpoint_rename in PHM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HC) as PHC;unfold ArithmeticQuantifierBlocks.raise in PHC;rewrite common_rename in PHC;try rewrite !binary_rename in PHC;try rewrite endpoint_rename in PHC.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;cbn [rename_formula] in PHP;try rewrite !binary_rename in PHP;try rewrite endpoint_rename in PHP.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HW) as PHW;unfold ArithmeticQuantifierBlocks.raise in PHW;cbn [rename_formula] in PHW;try rewrite !binary_rename in PHW;try rewrite endpoint_rename in PHW.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;try rewrite !binary_rename in PHB;try rewrite endpoint_rename in PHB.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ DA) as PDA;unfold ArithmeticQuantifierBlocks.raise in PDA;rewrite read_rename in PDA;try rewrite !binary_rename in PDA;try rewrite endpoint_rename in PDA.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ DU) as PDU;unfold ArithmeticQuantifierBlocks.raise in PDU;rewrite read_rename in PDU;try rewrite !binary_rename in PDU;try rewrite endpoint_rename in PDU.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BA) as PBA;unfold ArithmeticQuantifierBlocks.raise in PBA;cbn [rename_formula] in PBA;try rewrite !binary_rename in PBA;try rewrite endpoint_rename in PBA.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BU) as PBU;unfold ArithmeticQuantifierBlocks.raise in PBU;cbn [rename_formula] in PBU;try rewrite !binary_rename in PBU;try rewrite endpoint_rename in PBU.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ ST) as PST;unfold ArithmeticQuantifierBlocks.raise in PST;rewrite scope_rename in PST;try rewrite !binary_rename in PST;try rewrite endpoint_rename in PST.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ SB) as PSB;unfold ArithmeticQuantifierBlocks.raise in PSB;rewrite scope_rename in PSB;try rewrite !binary_rename in PSB;try rewrite endpoint_rename in PSB.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ SU) as PSU;unfold ArithmeticQuantifierBlocks.raise in PSU;rewrite scope_rename in PSU;try rewrite !binary_rename in PSU;try rewrite endpoint_rename in PSU.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ SX) as PSX;unfold ArithmeticQuantifierBlocks.raise in PSX;rewrite scope_rename in PSX;try rewrite !binary_rename in PSX;try rewrite endpoint_rename in PSX.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ SS) as PSS;unfold ArithmeticQuantifierBlocks.raise in PSS;rewrite ArithmeticCheckerFacts.fact_rename in PSS;try rewrite !binary_rename in PSS;try rewrite endpoint_rename in PSS.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ ET) as PET;unfold ArithmeticQuantifierBlocks.raise in PET;rewrite ArithmeticCallEnvelope.envelope_rename in PET;try rewrite !binary_rename in PET;try rewrite endpoint_rename in PET.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BX) as PBX;unfold ArithmeticQuantifierBlocks.raise in PBX;cbn [rename_formula] in PBX;try rewrite !binary_rename in PBX;try rewrite endpoint_rename in PBX.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BN) as PBN;unfold ArithmeticQuantifierBlocks.raise in PBN;cbn [rename_formula] in PBN;try rewrite !binary_rename in PBN;try rewrite endpoint_rename in PBN.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in HR.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HR].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,!binary_rename,bound_rename.
 eapply values;[relax PHM|relax PHC|relax PHP|relax PHW|relax PHB|relax PDA|relax PDU|relax PBA|relax PBU|relax PST|relax PSB|relax PSU|relax PSX|relax PSS|relax PET|relax PBX|relax PBN|eapply and_right;apply here|eapply and_left;apply here].
Defined.
End ArithmeticJointReadbackBetaResult.
Print Assumptions ArithmeticJointReadbackBetaResult.from_result.
