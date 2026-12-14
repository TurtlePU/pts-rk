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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticJointReadbackSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackRanges ArithmeticNormalizedInversion ArithmeticCertificateMassViews ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFactTransport ArithmeticTreeDeductions.
Module ArithmeticJointReadbackAtomic.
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
Definition common_smaller G P l w s a e n k v q
 (HI:derives G (common P l w s a e n k))
 (HW:derives G (Le v w)) (HQ:derives G (Le q s)) : derives G (common P l v q a e n k).
Proof.
 assert (HB:derives G (Le (bound l v q) (bound l w s))) by (apply bound_monotone;[apply reflexive|exact HW|exact HQ]).
 unfold common;apply and_intro;[exact (common_log_floor G P l w s a e n k HI)|].
 apply and_intro;[eapply transitive;[exact HQ|exact (common_mass_ceiling G P l w s a e n k HI)]|].
 apply and_intro;[exact (subcall_resource G l w v (mass_resource P) HW (common_mass_resource_bound G P l w s a e n k HI))|].
 apply and_intro;[exact (common_count_floor G P l w s a e n k HI)|].
 apply and_intro;[exact (common_source_count G P l w s a e n k HI)|].
 apply and_intro;[exact (common_source_envelope G P l w s a e n k HI)|].
 apply and_intro.
 - eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact HB]|exact (common_count_reserve G P l w s a e n k HI)].
 - apply and_intro.
   + eapply transitive;[apply ArithmeticReadbackRawReserve.monotone;[apply reflexive|exact HB]|exact (common_code_reserve G P l w s a e n k HI)].
   + apply and_intro.
     * eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact HB|exact (common_target_context G P l w s a e n k HI)].
     * apply and_intro;[|apply eq_reflexivity].
       eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact HB|exact (common_input_context G P l w s a e n k HI)].
Defined.
Definition atomic_readback G P n t d v
 (HM:derives G (conditions P))
 (HF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;t;unary CVar d;v])) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA [n;t;d;v]).
Proof.
 pose proof (ArithmeticNormalizedInversion.selected_view G ArithmeticNormalizedProgram.ReadN 2 CVar _
   (ArithmeticNormalizedInversion.normal_script_plan CVar) _ _ _ _ _ [n;t;unary CVar d;v] d eq_refl (normal_model G P HM) HF) as HV.
 eapply ArithmeticRelativeHornCases.run;[|exact HV].
 split;[|exact tt].
   unfold branch,ArithmeticQuantifierBlocks.raise;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
   match goal with |-derives ?D _=>
   pose proof (argument D ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
   [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;unary CVar d;v] 0 eq_refl (here _ _)) as EN;
   pose proof (argument D ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
   [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;unary CVar d;v] 1 eq_refl (here _ _)) as ET;
   pose proof (argument D ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
   [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;unary CVar d;v] 2 eq_refl (here _ _)) as ED;
   pose proof (argument D ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
   [Var 0;Var 1;unary CVar (Var 2);Var 3] [n;t;unary CVar d;v] 3 eq_refl (here _ _)) as EV;
   pose proof (recursive_premise D ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P))
   (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [n;t;unary CVar d;v]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HR end.
   cbn [nth] in ED;unfold up in ED;rewrite unary_rename in ED.
   eapply ArithmeticFactTransport.transport;[|exact HR].
   split;[exact EN|split;[exact ET|split;[eapply ArithmeticTreeDeductions.unary_injective;exact ED|split;[exact EV|exact tt]]]].

Defined.
Definition atomic_values G P p r n k E F t d N x v w l s a e q
 (HM:derives G (conditions P)) (HP:derives G (before (property P) p))
 (HZ:derives G (Le (bound l w s) p))
 (HI:derives G (replacement P true r n k E F t (unary CVar d) N x v w l s a e))
 (HQ:derives G (Le (Succ q) s))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadA k t d N q)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_resources G P true r n k E F t (unary CVar d) N x v w l s a e HI) as HC.
 assert (CH:derives G (replacement P false r n k E F t d N x v w l q a e)).
 { unfold replacement;apply and_intro;[eapply common_smaller;[exact HC|apply reflexive|apply forget_successor;exact HQ]|].
   apply and_intro;[exact HR|exact (and_right _ _ _ (and_right _ _ _ HI))]. }
 eapply result_enlarge;[exact HM|exact (output_mass G P l w s a e n k HC)| |].
 - apply bound_monotone;[apply reflexive|apply reflexive|apply forget_successor;exact HQ].
 - eapply prior_replacement;[exact HP| |exact CH].
   eapply transitive;[|exact HZ].
   apply ArithmeticReadbackRawReserve.edge.
   apply ArithmeticReadbackRecursionFuel.mass_child;
   [exact (common_log_floor G P l w s a e n k HC)|apply reflexive|exact HQ].
Defined.
Definition replacement_atomic G P p r n k E F t d N x v w l s a e
 (HM:derives G (conditions P)) (HP:derives G (before (property P) p))
 (HZ:derives G (Le (bound l w s) p))
 (HI:derives G (replacement P true r n k E F t (unary CVar d) N x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_read G P true r n k E F t (unary CVar d) N x v w l s a e HI) as HR.
 pose proof (atomic_readback G P k t d N HM (and_right _ _ _ HR)) as RA.
 pose proof (ArithmeticCertificateMassViews.pair_view G (carrier (mass_resource P)) (mass_table P) (atom CVar) d s
 (mass_model G P HM) (and_left _ _ _ HR)) as HMASSVIEW.
 pose proof (push 2 (carrier (mass_resource P)) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;try rewrite unary_rename in PHM.
 pose proof (push 2 (carrier (mass_resource P)) G _ HP) as PHP;unfold ArithmeticQuantifierBlocks.raise in PHP;rewrite before_rename,property_rename in PHP;cbn [map rename_term] in PHP;try rewrite unary_rename in PHP.
 pose proof (push 2 (carrier (mass_resource P)) G _ HZ) as PHZ;unfold ArithmeticQuantifierBlocks.raise in PHZ;cbn [rename_formula] in PHZ;rewrite bound_rename in PHZ;cbn [map rename_term] in PHZ;try rewrite unary_rename in PHZ.
 pose proof (push 2 (carrier (mass_resource P)) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI;cbn [map rename_term] in PHI;try rewrite unary_rename in PHI.
 pose proof (push 2 (carrier (mass_resource P)) G _ RA) as PRA;unfold ArithmeticQuantifierBlocks.raise in PRA;rewrite ArithmeticNormalizedFacts.fact_rename in PRA;cbn [map rename_term] in PRA;try rewrite unary_rename in PRA.
 unfold ArithmeticCertificateMassViews.view in HMASSVIEW;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HMASSVIEW].
 unfold ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 eapply atomic_values;[relax PHM|relax PHP|relax PHZ|relax PHI| |].
 - eapply transitive;[apply successor_monotone,ArithmeticDigitBounds.extend_left|eapply and_left;apply here].
 - apply and_intro;[eapply and_right;eapply and_right;apply here|relax PRA].
Defined.
End ArithmeticJointReadbackAtomic.
Print Assumptions ArithmeticJointReadbackAtomic.replacement_atomic.
