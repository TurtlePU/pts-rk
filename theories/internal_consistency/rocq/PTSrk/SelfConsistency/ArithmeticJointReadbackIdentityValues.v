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
Module ArithmeticJointReadbackIdentityValues.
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
Definition ready_context G P l a (HR:derives G (ready P l a)) : derives G (Le (source_bound P) (context_limit P)).
Proof. do 0 apply and_right in HR;exact (and_left _ _ _ HR). Defined.
Definition ready_code G P l a (HR:derives G (ready P l a)) : derives G (Le (source_bound P) (Exp (code_log P))).
Proof. do 1 apply and_right in HR;exact (and_left _ _ _ HR). Defined.
Definition ready_floor G P l a (HR:derives G (ready P l a)) : derives G (Le (ArithmeticTreeCodes.numeral 8) l).
Proof. do 2 apply and_right in HR;exact (and_left _ _ _ HR). Defined.
Definition ready_mass G P l a (HR:derives G (ready P l a)) : derives G (Le (Exp l) (mass_limit (mass_resource P))).
Proof. do 3 apply and_right in HR;exact (and_left _ _ _ HR). Defined.
Definition ready_count G P l a (HR:derives G (ready P l a)) : derives G (Le a (count_log P)).
Proof. do 4 apply and_right in HR;exact HR. Defined.
Definition field G P n I j (HI:derives G (identity P n I)) : derives G (Le (nth j [n;I] Zero) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [n;I] j HI). Defined.
Definition scope_query G P n k I (HM:derives G (conditions P))
 (BN:derives G (Le n (context_limit P))) (BK:derives G (Le k (context_limit P)))
 (BI:derives G (Le I (Exp (code_log P)))) : derives G
 (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;k;I]) (map_bound P)).
Proof.
 eapply transitive;[|exact (ArithmeticReplacementCodeSetup.scope_capacity G _ _ _ _ _ (raw_models G P HM))].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[exact BN|apply pair_monotone;[exact BK|apply pair_monotone;[exact BI|apply reflexive]]]].
Defined.
Definition fresh G P l a n D (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (BN:derives G (Le (Succ n) (context_limit P)))
 (BD:derives G (Le (lifted D) (Exp (code_log P)))) :
 derives G (result P (Succ n) (unary TVar Zero) (unary TVar Zero) (Exp l)).
Proof.
 assert (BF:derives G (Le (unary TVar Zero) (Exp (code_log P)))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BD]).
 assert (FN:derives G (Le (Succ n) (endpoint P))) by
 (eapply transitive;[exact BN|apply ArithmeticAdditionCancellation.extend_right]).
 assert (FF:derives G (Le (unary TVar Zero) (endpoint P))) by
 (eapply transitive;[exact BF|apply ArithmeticDigitBounds.extend_left]).
 assert (SF:derives G (scope P (Succ n) (unary TVar Zero))).
 { eapply (ArithmeticScopeConstructors.leaf G true);[exact (original_model G P HM)| |apply successor_monotone,zero|].
   - exact (ArithmeticEnvironmentMapScope.natural_zero G (environment_frame P (nodes P))
     (ArithmeticReplacementCodeSetup.scope_models G _ _ _ _ _ (raw_models G P HM))).
   - exact (scope_head G P (Succ n) (unary TVar Zero) HM BN BF). }
 pose proof (ArithmeticReadbackSupportLift.fresh_budget G l (ready_floor G P l a HR)) as FB.
 pose proof (ready_mass G P l a HR) as BM.
 assert (FM:derives G (Le ArithmeticReadbackSupportLift.fresh_mass (mass_limit (mass_resource P)))) by
 (eapply transitive;[exact FB|exact BM]).
 pose proof (ArithmeticReadbackSupportAssembly.leaf G true (mass_resource P) (endpoint P)
 (mass_table P) (syntax_table P) (Succ (syntax_bound P)) (normal_bound P) (normal_table P) (Succ n) Zero
 (mass_model G P HM) (normal_model G P HM) (assembly_capacity G P HM) SF FN FF
 (transitive G _ _ _ (ArithmeticReadbackMassConstructors.join_right G _ _) FM)) as HA.
 eapply ArithmeticReadbackSupportSyntax.from_supported;[exact (mass_model G P HM)|exact BM|exact FB|].
 eapply ArithmeticReadbackSupportAssembly.atomic;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)| |exact HA|exact FM|exact FN|exact FF|exact FF].
 apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
 eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact FM].
Defined.
Definition empty_value G P l a (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (BE:derives G (Le (atom GEmpty) (source_bound P))) : derives G (bundle P l a Zero (atom GEmpty)).
Proof.
 assert (EM:derives G (Le (atom GEmpty) (map_bound P))) by
 (eapply transitive;[exact BE|exact (source_capacity G P HM)]).
 pose proof (narrow G P (Exp a) HM (ArithmeticDigitBounds.positive G a)
 (ArithmeticExponentLaws.monotone G a (count_log P) (ready_count G P l a HR))) as WM.
 apply and_intro.
 - eapply ArithmeticHereditaryConstructors.scope_empty;[exact (environment_model G P HM)|].
   eapply scope_query;[exact HM|apply zero|apply zero|eapply transitive;[exact BE|exact (ready_code G P l a HR)]].
 - apply and_intro.
   + eapply ArithmeticReadbackSupportEnvironment.empty_left;exact (environment_model G P HM).
   + eapply ArithmeticEnvironmentNodes.empty;[exact (ArithmeticEnvironmentNodesSetup.list_model G _ WM)|].
     exact (ArithmeticEnvironmentNodesSetup.list_head G _ _ WM EM).
Defined.
Definition extension_value G P l a n I D (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (BN:derives G (Le (Succ n) (source_bound P)))
 (BI:derives G (Le I (source_bound P))) (BD:derives G (Le (lifted D) (source_bound P)))
 (HI:derives G (bundle P l a n I))
 (HD:derives G (ArithmeticHereditaryFacts.fact (source_table P) (Succ (source_bound P)) ArithmeticHereditaryProgram.EnvShift [I;D])) :
 derives G (bundle P l a (Succ n) (lifted D)).
Proof.
 pose proof (ArithmeticJointReadbackBinderInputs.source_map G P I D HM HD) as MD.
 pose proof (ArithmeticJointReadbackBinderInputs.mapped_raw G P I D HM MD) as RD.
 assert (NK:derives G (Le (Succ n) (context_limit P))) by
 (eapply transitive;[exact BN|exact (ready_context G P l a HR)]).
 assert (DC:derives G (Le (lifted D) (Exp (code_log P)))) by
 (eapply transitive;[exact BD|exact (ready_code G P l a HR)]).
 assert (DM:derives G (Le (lifted D) (map_bound P))) by
 (eapply transitive;[exact BD|exact (source_capacity G P HM)]).
 assert (IE:derives G (Le I (endpoint P))) by
 (eapply transitive;[exact BI|eapply transitive;[exact (ready_code G P l a HR)|apply ArithmeticDigitBounds.extend_left]]).
 assert (DE:derives G (Le D (endpoint P))) by
 (eapply transitive;[apply forget_successor,first_bound|eapply transitive;[exact DC|apply ArithmeticDigitBounds.extend_left]]).
 apply and_intro.
 - eapply (ArithmeticEnvironmentMapScope.raw_lift_scoped G (environment_frame P (nodes P)) (raw_table P));
   [exact (ArithmeticReplacementCodeSetup.scope_models G _ _ _ _ _ (raw_models G P HM))|
    exact (raw_model G P HM)|exact (and_left _ _ _ HI)|exact RD|].
   eapply scope_query;[exact HM|exact NK|exact NK|exact DC].
 - apply and_intro.
   + eapply ArithmeticReadbackSupportEnvironment.extension;[exact (environment_model G P HM)| |exact (fresh G P l a n D HM HR NK DC)].
     eapply (ArithmeticReadbackSupportShift.shift G (ArithmeticJointReadbackBinderSupport.shift_frame P));
     [exact (ArithmeticJointReadbackBinderSupport.shift_conditions G P HM)|exact (and_left _ _ _ (and_right _ _ _ HI))|exact MD|exact MD|].
     apply and_intro;[eapply transitive;[exact NK|apply ArithmeticAdditionCancellation.extend_right]|].
     apply and_intro;[eapply transitive;[apply forget_successor;exact NK|apply ArithmeticAdditionCancellation.extend_right]|].
     apply and_intro;[exact IE|apply and_intro;[exact IE|apply and_intro;[exact DE|apply and_intro;[exact DE|apply and_intro;[exact (ready_mass G P l a HR)|apply eq_reflexivity]]]]].
   + exact (ArithmeticEnvironmentNodesPreservation.lift G (worker_frame P (Exp a)) I D
     (narrow G P (Exp a) HM (ArithmeticDigitBounds.positive G a) (ArithmeticExponentLaws.monotone G a (count_log P) (ready_count G P l a HR)))
     (and_right _ _ _ (and_right _ _ _ HI)) RD DM).
Defined.
End ArithmeticJointReadbackIdentityValues.
Print Assumptions ArithmeticJointReadbackIdentityValues.empty_value.
Print Assumptions ArithmeticJointReadbackIdentityValues.extension_value.
