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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackIdentityValues.
Module ArithmeticJointReadbackIdentity.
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
Import ArithmeticJointReadbackIdentityValues.ArithmeticJointReadbackIdentityValues.
Definition empty_branch G P l a n I (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (HP:derives G (before (property P l a) n)) (HI:derives G (identity P n I)) :
 branch ArithmeticHereditaryProgram.identity_empty G (source_bound P) (syntax_table P) (Succ (syntax_bound P))
 (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [n;I]) (bundle P l a n I).
Proof.
 unfold branch;match goal with |-derives ?K _=>change (derives K (ArithmeticQuantifierBlocks.raise 0 (bundle P l a n I))) end;rewrite ArithmeticQuantifierBlocks.raise_zero.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticHereditaryProgram.identity_empty (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [Zero;atom GEmpty] [n;I] 0 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticHereditaryProgram.identity_empty (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [Zero;atom GEmpty] [n;I] 1 eq_refl (here _ _)) as EI end.
 cbn [nth] in EN,EI.
 unfold up in EN,EI;rewrite !term_identity in EN,EI.
 change (derives (matrix ArithmeticHereditaryProgram.identity_empty (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [n;I])::G) (bundle P l a n I)).
 eapply bundle_environment;[exact EI|eapply bundle_context;[exact EN|]].
 eapply empty_value;[apply under;exact HM|apply under;exact HR|].
 eapply left_equality;[apply symmetry;exact EI|apply under;exact (field G P n I 1 HI)].
Defined.
Definition node_branch G P l a n I (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (HP:derives G (before (property P l a) n)) (HI:derives G (identity P n I)) :
 branch ArithmeticHereditaryProgram.identity_extension G (source_bound P) (syntax_table P) (Succ (syntax_bound P))
 (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [n;I]) (bundle P l a n I).
Proof.
 pose proof (push 3 (source_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 3 (source_bound P) G _ HR) as PHR;unfold ArithmeticQuantifierBlocks.raise in PHR;rewrite ready_rename in PHR.
 pose proof (push 3 (source_bound P) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 3 (source_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite identity_rename in PHI.
 unfold branch;unfold ArithmeticQuantifierBlocks.raise;rewrite bundle_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticHereditaryProgram.identity_extension (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;I] 0 eq_refl (here _ _)) as EN end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticHereditaryProgram.identity_extension (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [n;I] 1 eq_refl (here _ _)) as EI end.
 cbn [nth] in EN,EI.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticHereditaryProgram.identity_extension (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [n;I]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Identity) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as PI end.
 match goal with |-derives ?K _=>pose proof (recursive_premise K ArithmeticHereditaryProgram.identity_extension (syntax_table P) (Succ (syntax_bound P)) (source_table P) (Succ (source_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Identity [n;I]) 1 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as PD end.
 eapply bundle_environment;[exact EI|eapply bundle_context;[exact EN|]].
 eapply (extension_value _ (up_parameters 3 P) (up 3 l) (up 3 a) (Var 0) (Var 1) (Var 2));
 [relax PHM|relax PHR| | | | |exact PD].
 - eapply left_equality;[apply symmetry;exact EN|exact (field _ (up_parameters 3 P) (up 3 n) (up 3 I) 0 (under _ _ _ PHI))].
 - exact (field _ (up_parameters 3 P) (Var 0) (Var 1) 1 PI).
 - eapply left_equality;[apply symmetry;exact EI|exact (field _ (up_parameters 3 P) (up 3 n) (up 3 I) 1 (under _ _ _ PHI))].
 - eapply use_at;[eapply prior;[relax PHP|eapply right_equality;[exact EN|apply reflexive]]|exact PI].
Defined.
Definition point_step G P l a n I (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (HP:derives G (before (property P l a) n)) (HI:derives G (identity P n I)) : derives G (bundle P l a n I).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact (source_model G P HM)|exact HI].
 split;[exact (empty_branch G P l a n I HM HR HP HI)|split;[exact (node_branch G P l a n I HM HR HP HI)|exact tt]].
Defined.
Definition at_step G P l a n (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (HP:derives G (before (property P l a) n)) : derives G (at_length P l a n).
Proof.
 pose proof (push 1 (source_bound P) G _ HM) as PM;unfold ArithmeticQuantifierBlocks.raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (source_bound P) G _ HR) as PR;unfold ArithmeticQuantifierBlocks.raise in PR;rewrite ready_rename in PR.
 pose proof (push 1 (source_bound P) G _ HP) as PP;unfold ArithmeticQuantifierBlocks.raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PR|relax PP|apply here].
Defined.
Definition all_identities G P l a (HM:derives G (conditions P)) (HR:derives G (ready P l a)) : derives G (All (property P l a)).
Proof.
 apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HR) as PR;rewrite ready_rename in PR.
 apply all_intro,imp_intro;eapply at_step;[relax PM|relax PR|].
 match goal with |-derives ?K _=>refine (eq_rect _ (fun F=>derives K F) _ _ (past_property P l a)) end;apply here.
Defined.
Definition from_identity G P l a n I (HM:derives G (conditions P)) (HR:derives G (ready P l a))
 (HI:derives G (identity P n I)) : derives G (bundle P l a n I).
Proof. pose proof (all_elim G _ n (all_identities G P l a HM HR)) as K;rewrite property_inst in K;exact (use_at G P l a n I K HI). Defined.
Definition ready_common G P l w s a e n k (HC:derives G (common P l w s a e n k))
 (HS:derives G (Le (Succ Zero) s)) : derives G (ready P l a).
Proof.
 assert (AS:derives G (Le (Exp a) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (current_count G P l w s a e n k HC)).
 assert (NS:derives G (Le (source_bound P) (nodes P))) by
 (eapply transitive;[apply forget_successor;exact (common_source_count G P l w s a e n k HC)|exact AS]).
 apply and_intro.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|].
   eapply context_count;[exact (common_target_context G P l w s a e n k HC)|eapply transitive;[exact HS|apply input_bound]|exact NS].
 - apply and_intro.
   + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
     eapply ArithmeticCallEnvelope.enlarge;[exact (current_code G P l w s a e n k HC)|].
     eapply small_envelope;[exact HC|apply ArithmeticAdditionCancellation.extend_right].
   + apply and_intro;[exact (common_log_floor G P l w s a e n k HC)|].
     apply and_intro;[exact (input_mass G P l w s a e n k HC)|exact (current_count G P l w s a e n k HC)].
Defined.
End ArithmeticJointReadbackIdentity.
Print Assumptions ArithmeticJointReadbackIdentity.from_identity.
Print Assumptions ArithmeticJointReadbackIdentity.ready_common.
