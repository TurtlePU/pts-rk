(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
From Stdlib Require Import Lists.List Lia.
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
Module ArithmeticJointReadbackUpdates.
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

Definition node_model G P (HM:derives G (conditions P)) :
 derives G (ArithmeticTermNodesProgram.model (count_bound P) (count_table P)).
Proof. exact (ArithmeticSubstitutionCodeSetup.node_model G _ _ _ _ _ _ _ (weak_models G P HM)). Defined.
Definition weak_code_models G P (HM:derives G (conditions P)) :
 derives G (ArithmeticWeakTargetCodeSetup.models (syntax_bound P) (syntax_table P)
 (normal_bound P) (normal_table P) (count_bound P) (count_table P) (contexts P) (nodes P) (code_log P)).
Proof. apply and_intro;[exact (weak_models G P HM)|exact (normal_model G P HM)]. Defined.
Definition weak_exponent P a e:=ArithmeticSubstitutionCodeSetup.budget (contexts P) (nodes P) e (Exp a).
Lemma weak_exponent_rename P a e rho : rename_term rho (weak_exponent P a e)=
 weak_exponent (rename_parameters rho P) (rename_term rho a) (rename_term rho e).
Proof. reflexivity. Qed.
Definition updated P a e h u:=And
 (ArithmeticReadbackRawReserve.reserve (Succ Zero) (Add a a) h (count_log P))
 (And (ArithmeticReadbackRawReserve.reserve (rate P) (Succ (weak_exponent P a e)) h (code_log P))
 (And (counted P (Add a a) u) (ArithmeticPairEnvelope.envelope (weak_exponent P a e) u))).
Lemma updated_rename P a e h u rho : rename_formula rho (updated P a e h u)=
 updated (rename_parameters rho P) (rename_term rho a) (rename_term rho e) (rename_term rho h) (rename_term rho u).
Proof. unfold updated;cbn [rename_formula];rewrite !ArithmeticReadbackRawReserve.reserve_rename,
 counted_rename,ArithmeticCallEnvelope.envelope_rename,weak_exponent_rename;reflexivity. Qed.
Definition weak_update_values G P l w s a e n k j t d u c h
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (BJ:derives G (Le j (context_limit P)))
 (HT:derives G (ArithmeticTermNodesProgram.fact (count_bound P) (count_table P) t c))
 (BC:derives G (Le c (Exp a))) (ST:derives G (scope P j t))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [j;t;d;u]))
 (HK:derives G (Le (Succ h) (bound l w s)))
 (ET:derives G (ArithmeticPairEnvelope.envelope e t)) : derives G (updated P a e h u).
Proof.
 pose proof (common_count_reserve G P l w s a e n k HC) as CR.
 pose proof (common_code_reserve G P l w s a e n k HC) as ER.
 assert (BS:derives G (Le (Exp a) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (current_count G P l w s a e n k HC)).
 pose proof (ArithmeticReadbackCountReserve.weak_step G (syntax_bound P) (syntax_table P)
 (normal_bound P) (normal_table P) (count_bound P) (count_table P) a (bound l w s) h
 (count_log P) t j d u c (original_model G P HM) (normal_model G P HM) (node_model G P HM)
 (weak_count_capacity G P HM) HT HF HK CR BC) as NC.
 pose proof (ArithmeticReadbackStepReserve.advance G (rate P)
 (ArithmeticSubstitutionCodeSetup.cost (contexts P) (nodes P)) (nodes P) (code_log P)
 e (Exp a) (bound l w s) h (weak_rate G P HM) BS HK ER) as EC.
 assert (EB:derives G (Le (weak_exponent P a e) (code_log P))).
 { apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ EC). }
 assert (EO:derives G (ArithmeticPairEnvelope.envelope (weak_exponent P a e) u)).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticWeakTargetCodeSetup.budget_monotone;[apply reflexive|exact BC]|].
   eapply ArithmeticWeakTargetCodeEnvelope.bound;
   [exact (weak_code_models G P HM)|exact HT|exact ST|exact HF| | | |exact ET].
   - apply ArithmeticAdditionOrder.monotone;[exact BJ|eapply transitive;[exact BC|exact BS]].
   - eapply transitive;[exact BC|exact BS].
   - eapply transitive;[apply ArithmeticWeakTargetCodeSetup.budget_monotone;[apply reflexive|exact BC]|exact EB]. }
 apply and_intro;[exact (and_left _ _ _ NC)|].
 apply and_intro;[exact EC|apply and_intro;[exact (and_right _ _ _ NC)|exact EO]].
Defined.
Definition weak_update G P l w s a e n k j t d u h
 (HM:derives G (conditions P)) (HC:derives G (common P l w s a e n k))
 (BJ:derives G (Le j (context_limit P))) (HT:derives G (counted P a t))
 (ST:derives G (scope P j t))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [j;t;d;u]))
 (HK:derives G (Le (Succ h) (bound l w s)))
 (ET:derives G (ArithmeticPairEnvelope.envelope e t)) : derives G (updated P a e h u).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite common_rename in PC.
 pose proof (renaming _ _ Datatypes.S BJ) as PJ;cbn [rename_formula] in PJ.
 pose proof (renaming _ _ Datatypes.S ST) as PS;rewrite scope_rename in PS.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticNormalizedFacts.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (renaming _ _ Datatypes.S HK) as PK;cbn [rename_formula] in PK;rewrite bound_rename in PK.
 pose proof (renaming _ _ Datatypes.S ET) as PE;rewrite ArithmeticCallEnvelope.envelope_rename in PE.
 eapply ex_elim;[exact HT|];unfold shift_formula;rewrite updated_rename.
 eapply weak_update_values;
 [relax PM|relax PC|relax PJ|eapply and_right;apply here|eapply and_left;apply here|relax PS|relax PF|relax PK|relax PE].
Defined.
Definition updated_count G P a e h u (HU:derives G (updated P a e h u)) : derives G (counted P (Add a a) u).
Proof. exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HU))). Defined.
Definition updated_envelope G P a e h u (HU:derives G (updated P a e h u)) :
 derives G (ArithmeticPairEnvelope.envelope (weak_exponent P a e) u).
Proof. exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HU))). Defined.
Definition updated_code G P a e h u (HU:derives G (updated P a e h u)) : derives G (Le u (Exp (code_log P))).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[|exact (updated_envelope G P a e h u HU)].
 apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ (and_left _ _ _ (and_right _ _ _ HU))).
Defined.
Definition scope_head G P j u (HM:derives G (conditions P))
 (BJ:derives G (Le j (context_limit P))) (BU:derives G (Le u (Exp (code_log P)))) :
 derives G (Le (invoke Scope [j;u]) (syntax_bound P)).
Proof.
 eapply transitive;[|exact (ArithmeticSubstitutionCodeSetup.scope_capacity G _ _ _ _ _ _ _ (weak_models G P HM))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact BJ|apply ArithmeticAdditionCancellation.extend_right]|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact BU|apply reflexive].
Defined.
Definition updated_scope G P a e h j t d u (HM:derives G (conditions P))
 (BJ:derives G (Le j (context_limit P)))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [j;t;d;u]))
 (HU:derives G (updated P a e h u)) : derives G (scope P j u).
Proof.
 eapply (ArithmeticReadbackScopes.endpoint_scope _ ArithmeticReadbackScopeSyntax.WeakRead true
 (normal_bound P) (syntax_bound P) (syntax_bound P) (syntax_table P) (normal_table P) (syntax_table P));
 [apply reflexive|exact (original_model G P HM)|exact (original_model G P HM)|exact (normal_model G P HM)|exact HF|].
 exact (scope_head G P j u HM BJ (updated_code G P a e h u HU)).
Defined.
Definition common_updated G P l w s a e n k q u
 (HC:derives G (common P l w s a e n k)) (HQ:derives G (Le q s))
 (HU:derives G (updated P a e (bound l w q) u)) :
 derives G (common P l w q (Add a a) (weak_exponent P a e) n k).
Proof.
 pose proof (ArithmeticJointReadbackAtomic.common_smaller G P l w s a e n k w q HC (reflexive G w) HQ) as CH.
 unfold common;apply and_intro;[exact (common_log_floor G P l w q a e n k CH)|].
 apply and_intro;[exact (common_mass_ceiling G P l w q a e n k CH)|].
 apply and_intro;[exact (common_mass_resource_bound G P l w q a e n k CH)|].
 apply and_intro;[eapply transitive;[exact (common_count_floor G P l w q a e n k CH)|apply ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact (common_source_count G P l w q a e n k CH)|apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right]|].
 apply and_intro;[eapply transitive;[exact (common_source_envelope G P l w q a e n k CH)|apply ArithmeticReplacementCodeBudget.input_lower]|].
 apply and_intro;[exact (and_left _ _ _ HU)|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ HU))|].
 apply and_intro;[exact (common_target_context G P l w q a e n k CH)|].
 apply and_intro;[exact (common_input_context G P l w q a e n k CH)|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackUpdates.
Print Assumptions ArithmeticJointReadbackUpdates.weak_update.
Print Assumptions ArithmeticJointReadbackUpdates.updated_scope.
Print Assumptions ArithmeticJointReadbackUpdates.common_updated.
