(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
Module ArithmeticJointReadbackResources.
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

Definition original_model G P (HM:derives G (conditions P)) :
 derives G (model (syntax_bound P) (syntax_table P) (Succ (syntax_bound P))).
Proof. exact (ArithmeticSubstitutionCodeSetup.syntax_model G _ _ _ _ _ _ _ (weak_models G P HM)). Defined.
Definition environment_model G P (HM:derives G (conditions P)) :
 derives G (ArithmeticHereditaryFacts.model (map_bound P) (syntax_table P) (Succ (syntax_bound P)) (map_table P) (Succ (map_bound P))).
Proof. exact (ArithmeticReplacementCodeSetup.environment_model G _ _ _ _ _ (raw_models G P HM)). Defined.
Definition raw_model G P (HM:derives G (conditions P)) :
 derives G (ArithmeticRawReplacementProgram.model (map_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (map_bound P))).
Proof. exact (ArithmeticEnvironmentNodesSetup.raw_model G _ (ArithmeticReplacementCodeSetup.worker_models G _ _ _ _ _ (raw_models G P HM))). Defined.
Definition read_positive G P op n t c v s (HM:derives G (conditions P))
 (HF:derives G (read P op n t c v s)) : derives G (Le (Succ Zero) s).
Proof. exact (ArithmeticCertificateMassPositive.positive G _ _ c s (mass_model G P HM) (and_left _ _ _ HF)). Defined.
Definition output_mass G P l w s a e n k (HI:derives G (common P l w s a e n k)) :
 derives G (Le (bound l w s) (mass_limit (mass_resource P))).
Proof. apply global_bound;[exact (common_mass_ceiling G P l w s a e n k HI)|exact (common_mass_resource_bound G P l w s a e n k HI)]. Defined.
Definition log_bound G P l w s a e n k (HI:derives G (common P l w s a e n k)) :
 derives G (Le l (mass_resource P)).
Proof. eapply transitive;[apply factor_right,positive|exact (common_mass_resource_bound G P l w s a e n k HI)]. Defined.
Definition input_mass G P l w s a e n k (HI:derives G (common P l w s a e n k)) :
 derives G (Le (Exp l) (mass_limit (mass_resource P))).
Proof. apply ArithmeticExponentLaws.monotone;eapply transitive;[exact (log_bound G P l w s a e n k HI)|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition current_count G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le a (count_log P)).
Proof. exact (ArithmeticReadbackRawReserve.current G _ _ _ _ (common_count_reserve G P l w s a e n k HI)). Defined.
Definition current_code G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le e (code_log P)).
Proof. apply forget_successor;exact (ArithmeticReadbackRawReserve.current G _ _ _ _ (common_code_reserve G P l w s a e n k HI)). Defined.
Definition target_context_bound G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le n (context_limit P)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (common_target_context G P l w s a e n k HI)]. Defined.
Definition input_context_bound G P l w s a e n k (HI:derives G (common P l w s a e n k)) : derives G (Le k (context_limit P)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact (common_input_context G P l w s a e n k HI)]. Defined.
Definition raw_bound G P l w s a e n k t (HI:derives G (common P l w s a e n k))
 (HT:derives G (ArithmeticPairEnvelope.envelope e t)) : derives G (Le t (endpoint P)).
Proof. eapply transitive with (t:=Exp (code_log P));[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact (ArithmeticCallEnvelope.enlarge G e (code_log P) t (current_code G P l w s a e n k HI) HT).
Defined.
Definition small_envelope G P l w s a e n k t (HI:derives G (common P l w s a e n k))
 (HT:derives G (Le t (Add (source_bound P) (context_limit P)))) :
 derives G (ArithmeticPairEnvelope.envelope e t).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|apply ArithmeticNumericEnvelopes.value_envelope].
 eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;exact HT|exact (common_source_envelope G P l w s a e n k HI)]. Defined.
Definition source_endpoint_bound G P l w s a e n k t (HI:derives G (common P l w s a e n k))
 (HT:derives G (Le t (source_bound P))) : derives G (Le t (endpoint P)).
Proof. eapply raw_bound;[exact HI|].
 eapply small_envelope;[exact HI|eapply transitive;[exact HT|apply ArithmeticAdditionCancellation.extend_right]]. Defined.
Definition result_from_read G P l w s a e n k t c v q
 (HM:derives G (conditions P)) (HI:derives G (common P l w s a e n k))
 (HB:derives G (Le q (bound l w s))) (HF:derives G (read P ArithmeticNormalizedProgram.ReadN n t c v q)) :
 derives G (result P n t v (bound l w s)).
Proof. eapply ArithmeticReadbackSupportSyntax.from_supported;
 [exact (mass_model G P HM)|exact (output_mass G P l w s a e n k HI)|exact HB|exact HF]. Defined.
Definition result_enlarge G P n t v b d
 (HM:derives G (conditions P)) (BD:derives G (Le d (mass_limit (mass_resource P))))
 (HB:derives G (Le b d)) (HF:derives G (result P n t v b)) : derives G (result P n t v d).
Proof.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HM) as PM;
 unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ BD) as PD;
 unfold ArithmeticQuantifierBlocks.raise in PD;cbn [rename_formula] in PD.
 pose proof (push 2 (ArithmeticReadbackSupportSyntax.witness_limit (mass_resource P)) G _ HB) as PB;
 unfold ArithmeticQuantifierBlocks.raise in PB;cbn [rename_formula] in PB.
 unfold result,ArithmeticReadbackSupportSyntax.certificate in HF;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HF].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename.
 eapply ArithmeticReadbackSupportSyntax.from_supported.
 - eapply mass_model;relax PM.
 - relax PD.
 - eapply transitive;[eapply and_left;apply here|relax PB].
 - eapply and_right;apply here.
Defined.
End ArithmeticJointReadbackResources.
Print Assumptions ArithmeticJointReadbackResources.result_from_read.
Print Assumptions ArithmeticJointReadbackResources.result_enlarge.
