(** Derive binder-lift scope, entry counts, code bounds and surviving
    resources from actual map facts. Entry counts and accepted masses do not
    grow when crossing a binder. *)
From Stdlib Require Import Lists.List Lia.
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
Module ArithmeticJointReadbackBinderResources.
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

Definition lifted E:=binary GExtend E (unary TVar Zero).
Lemma lifted_rename E rho : rename_term rho (lifted E)=lifted (rename_term rho E).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Definition context_step G P n h0 h
 (HK:derives G (Le (Add n (Mul h0 (nodes P))) (context_limit P)))
 (HH:derives G (Le (Succ h) h0)) :
 derives G (Le (Add (Succ n) (Mul h (nodes P))) (context_limit P)).
Proof.
 eapply transitive;[|exact HK].
 eapply left_equality.
 - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,ArithmeticSuccessorDeductions.left_successor].
 - apply ArithmeticAdditionOrder.right_monotone.
   eapply transitive;[apply ArithmeticReadbackRecursionFuel.coefficient_gap,ArithmeticDigitBounds.positive|].
   apply ArithmeticProductComparison.left_monotone;exact HH.
Defined.
Definition lift_data P a e h n k D:=And
 (ArithmeticReadbackRawReserve.reserve (rate P) (Succ (raw_exponent P a e)) h (code_log P))
 (And (scoped P (Succ n) (Succ k) (lifted D))
 (And (listed P a (lifted D)) (ArithmeticPairEnvelope.envelope (raw_exponent P a e) (lifted D)))).
Lemma lift_data_rename P a e h n k D rho : rename_formula rho (lift_data P a e h n k D)=lift_data
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e) (rename_term rho h)
 (rename_term rho n) (rename_term rho k) (rename_term rho D).
Proof. unfold lift_data;cbn [rename_formula];rewrite ArithmeticReadbackRawReserve.reserve_rename,
 scoped_rename,listed_rename,ArithmeticCallEnvelope.envelope_rename,raw_exponent_rename,!lifted_rename;reflexivity. Qed.
Definition lift_update G P l w s a e n k E D h
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (HH:derives G (Le (Succ h) (bound l w s)))
 (HE:derives G (scoped P n k E)) (HL:derives G (listed P a E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact (raw_table P) (Succ (map_bound P)) ArithmeticRawReplacementProgram.Map [E;D]))
 (EE:derives G (ArithmeticPairEnvelope.envelope e E)) :
 derives G (lift_data P a e h n k D).
Proof.
 pose proof (raw_models G P HM) as RM.
 assert (AS:derives G (Le (Exp a) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (current_count G P l w s a e n k HC)).
 pose proof (ArithmeticReadbackStepReserve.advance G (rate P) (raw_cost P) (nodes P) (code_log P)
 e (Exp a) (bound l w s) h (replacement_rate G P HM) AS HH (common_code_reserve G P l w s a e n k HC)) as ER.
 assert (BC:derives G (Le (raw_exponent P a e) (code_log P))) by
 (apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ ER)).
 assert (PH:derives G (Le (Succ Zero) (bound l w s))) by
 (eapply transitive;[apply successor_monotone,zero|exact HH]).
 assert (RS:derives G (ArithmeticReplacementCodeReserves.reserves (environment_frame P (nodes P))
 (context_limit P) (context_limit P) (code_log P) n k (Exp a) e)).
 { apply and_intro;[exact (context_count G P n (bound l w s) (Exp a) (common_target_context G P l w s a e n k HC) PH AS)|].
   apply and_intro;[exact (context_count G P k (bound l w s) (Exp a) (common_input_context G P l w s a e n k HC) PH AS)|exact BC]. }
 assert (LS:derives G (listed P (count_log P) E)).
 { eapply list_enlarge;[exact HM|exact AS|apply reflexive| |exact HL].
   apply reflects;exact (field_bound G (map_table P) (Succ (map_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [n;k;E] 2 HE). }
 pose proof (ArithmeticReplacementCodeReserves.lift_envelope G (environment_frame P (nodes P)) (raw_table P)
 (context_limit P) (context_limit P) (code_log P) n k (Exp a) e E D RM HE LS HF RS EE) as ED.
 pose proof (ArithmeticReplacementCodeReserves.lift_scoped G (environment_frame P (nodes P)) (raw_table P)
 (context_limit P) (context_limit P) (code_log P) n k (Exp a) e E D RM HE HF (ArithmeticDigitBounds.positive G a) RS ED) as SD.
 assert (EO:derives G (ArithmeticPairEnvelope.envelope (raw_exponent P a e) (lifted D))).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.lift_budget,ArithmeticDigitBounds.positive|exact ED]. }
 assert (BD:derives G (Le (lifted D) (map_bound P))).
 { eapply code_map;[exact HM|].
   eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply ArithmeticCallEnvelope.enlarge;[exact BC|exact EO]]. }
 apply and_intro;[exact ER|apply and_intro;[exact SD|apply and_intro;[|exact EO]]].
 exact (ArithmeticEnvironmentNodesPreservation.lift G (worker_frame P (Exp a)) E D
 (narrow G P (Exp a) HM (ArithmeticDigitBounds.positive G a) AS) HL HF BD).
Defined.
Definition lift_code G P a e h n k D (HD:derives G (lift_data P a e h n k D)) :
 derives G (Le (lifted D) (Exp (code_log P))).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HD)))].
 apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ (and_left _ _ _ HD)).
Defined.
Definition common_recontext G P l w s a e n k v q f j i
 (HC:derives G (common P l w s a e n k))
 (VW:derives G (Le v w)) (QS:derives G (Le q s)) (EF:derives G (Le e f))
 (ER:derives G (ArithmeticReadbackRawReserve.reserve (rate P) (Succ f) (bound l v q) (code_log P)))
 (CJ:derives G (Le (Add j (Mul (bound l v q) (nodes P))) (context_limit P)))
 (CI:derives G (Le (Add i (Mul (bound l v q) (nodes P))) (context_limit P))) :
 derives G (common P l v q a f j i).
Proof.
 pose proof (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n k v q HC VW QS) as CH.
 unfold common;apply and_intro;[exact (common_log_floor G P l v q a e n k CH)|].
 apply and_intro;[exact (common_mass_ceiling G P l v q a e n k CH)|].
 apply and_intro;[exact (common_mass_resource_bound G P l v q a e n k CH)|].
 apply and_intro;[exact (common_count_floor G P l v q a e n k CH)|].
 apply and_intro;[exact (common_source_count G P l v q a e n k CH)|].
 apply and_intro;[eapply transitive;[exact (common_source_envelope G P l v q a e n k CH)|exact EF]|].
 apply and_intro;[exact (common_count_reserve G P l v q a e n k CH)|].
 apply and_intro;[exact ER|apply and_intro;[exact CJ|apply and_intro;[exact CI|apply eq_reflexivity]]].
Defined.
Definition lift_common G P l w s a e n k v q D
 (HC:derives G (common P l w s a e n k))
 (VW:derives G (Le v w)) (QS:derives G (Le q s))
 (HH:derives G (Le (Succ (bound l v q)) (bound l w s)))
 (HD:derives G (lift_data P a e (bound l v q) n k D)) :
 derives G (common P l v q a (raw_exponent P a e) (Succ n) (Succ k)).
Proof.
 eapply common_recontext;[exact HC|exact VW|exact QS|apply ArithmeticReplacementCodeBudget.input_lower|exact (and_left _ _ _ HD)| |].
 - exact (context_step G P n (bound l w s) (bound l v q) (common_target_context G P l w s a e n k HC) HH).
 - exact (context_step G P k (bound l w s) (bound l v q) (common_input_context G P l w s a e n k HC) HH).
Defined.
End ArithmeticJointReadbackBinderResources.
Print Assumptions ArithmeticJointReadbackBinderResources.context_step.
Print Assumptions ArithmeticJointReadbackBinderResources.lift_update.
Print Assumptions ArithmeticJointReadbackBinderResources.lift_common.
