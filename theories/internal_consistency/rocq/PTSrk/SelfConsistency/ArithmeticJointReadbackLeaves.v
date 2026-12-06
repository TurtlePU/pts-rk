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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackResources ArithmeticReadbackConstructors ArithmeticNumeralDeductions ArithmeticReadbackMassConstructors ArithmeticRawReplacementFunctionLeaves ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionLeaves ArithmeticFactTransport.
Module ArithmeticJointReadbackLeaves.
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

Import ArithmeticJointReadbackResources.ArithmeticJointReadbackResources.
Definition leaf_mass variable:=ArithmeticReadbackMassConstructors.unary_mass
 (Succ (atom CVar)) (Succ (atom (ArithmeticReadbackConstructors.leaf_tag variable))).
Definition leaf_small G variable : derives G (Le (leaf_mass variable) (ArithmeticTreeCodes.numeral 256)).
Proof.
 destruct variable.
 - change (derives G (Le (Succ (Add (ArithmeticTreeCodes.numeral 22) (ArithmeticTreeCodes.numeral 6))) (ArithmeticTreeCodes.numeral 256))).
   eapply left_equality;[apply symmetry,successor,ArithmeticNumeralDeductions.add|].
   change (derives G (Le (ArithmeticTreeCodes.numeral 29) (ArithmeticTreeCodes.numeral 256))).
   apply ArithmeticNumeralDeductions.order;lia.
 - change (derives G (Le (Succ (Add (ArithmeticTreeCodes.numeral 22) (ArithmeticTreeCodes.numeral 5))) (ArithmeticTreeCodes.numeral 256))).
   eapply left_equality;[apply symmetry,successor,ArithmeticNumeralDeductions.add|].
   change (derives G (Le (ArithmeticTreeCodes.numeral 28) (ArithmeticTreeCodes.numeral 256))).
   apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition leaf_value G variable P l w s a e n k i
 (HM:derives G (conditions P)) (HI:derives G (common P l w s a e n k))
 (HS:derives G (Le (Succ Zero) s))
 (HT:derives G (scope P n (unary (ArithmeticReadbackConstructors.leaf_tag variable) i)))
 (BT:derives G (Le (unary (ArithmeticReadbackConstructors.leaf_tag variable) i) (endpoint P))) :
 derives G (result P n (unary (ArithmeticReadbackConstructors.leaf_tag variable) i)
 (unary (ArithmeticReadbackConstructors.leaf_tag variable) i) (bound l w s)).
Proof.
 assert (BO:derives G (Le (leaf_mass variable) (bound l w s))).
 { eapply transitive;[apply leaf_small|].
   eapply transitive;[apply constant_floor;exact (common_log_floor G P l w s a e n k HI)|].
   apply ArithmeticDigitBounds.product_lower;exact HS. }
 assert (BC:derives G (Le (leaf_mass variable) (mass_limit (mass_resource P)))) by
 (eapply transitive;[exact BO|exact (output_mass G P l w s a e n k HI)]).
 assert (BN:derives G (Le n (endpoint P))) by
 (eapply transitive;[exact (target_context_bound G P l w s a e n k HI)|apply ArithmeticAdditionCancellation.extend_right]).
 pose proof (ArithmeticReadbackSupportAssembly.leaf G variable (mass_resource P) (endpoint P)
 (mass_table P) (syntax_table P) (Succ (syntax_bound P)) (normal_bound P) (normal_table P) n i
 (mass_model G P HM) (normal_model G P HM) (assembly_capacity G P HM) HT BN BT
 (transitive G _ _ _ (ArithmeticReadbackMassConstructors.join_right G _ _) BC)) as HA.
 eapply result_from_read;[exact HM|exact HI|exact BO|].
 eapply ArithmeticReadbackSupportAssembly.atomic;
 [exact (mass_model G P HM)|exact (normal_model G P HM)|exact (assembly_capacity G P HM)| |exact HA|exact BC|exact BN|exact BT|exact BT].
 apply ArithmeticReadbackMassConstructors.tag_fact;[exact (mass_model G P HM)|].
 eapply transitive;[apply ArithmeticReadbackMassConstructors.join_left|exact BC].
Defined.
Definition source_function_frame P:=ArithmeticHereditaryFunctionSetup.HereditaryFunctionParameters
 (syntax_bound P) (source_bound P) (syntax_table P) (source_table P).
Definition source_function_models G P (HM:derives G (conditions P)) :
 derives G (ArithmeticHereditaryFunctionSetup.conditions (source_function_frame P)).
Proof. apply and_intro;[exact (original_model G P HM)|exact (source_model G P HM)]. Defined.
Definition replacement_sort G P r n k E F i x v w l s a e
 (HM:derives G (conditions P))
 (HI:derives G (replacement P false r n k E F (unary TSort i) (atom TSort) (unary TSort i) x v w l s a e)) :
 derives G (result P n x v (bound l w s)).
Proof.
 pose proof (replacement_resources G P false r n k E F _ _ _ x v w l s a e HI) as HC.
 pose proof (replacement_source G P false r n k E F _ _ _ x v w l s a e HI) as HF.
 pose proof (ArithmeticRawReplacementFunctionLeaves.sort_value G (map_bound P) (syntax_table P)
 (Succ (syntax_bound P)) (raw_table P) n E i x (raw_model G P HM)
 (replacement_raw G P false r n k E F _ _ _ x v w l s a e HI)) as EX.
 pose proof (ArithmeticHereditaryFunctionLeaves.sort_value G (source_function_frame P) r n F i v
 (source_function_models G P HM) HF) as EV.
 eapply ArithmeticReadbackSupportSyntax.certificate_v_equal;[exact EV|].
 eapply ArithmeticReadbackSupportSyntax.certificate_t_equal;[exact EX|].
 eapply (leaf_value G false P l w s a e n k i);[exact HM|exact HC| | |].
 - exact (read_positive G P ArithmeticNormalizedProgram.ReadA k (unary TSort i) (atom TSort) (unary TSort i) s HM
   (replacement_read G P false r n k E F _ _ _ x v w l s a e HI)).
 - eapply ArithmeticFactTransport.transport;[|exact (replacement_output_scope G P false r n k E F _ _ _ x v w l s a e HI)].
   split;[apply eq_reflexivity|split;[apply symmetry;exact EX|exact tt]].
 - eapply source_endpoint_bound;[exact HC|].
   apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P))
    (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) [r;n;F;unary TSort i;v] 3 HF).
Defined.
End ArithmeticJointReadbackLeaves.
Print Assumptions ArithmeticJointReadbackLeaves.leaf_value.
Print Assumptions ArithmeticJointReadbackLeaves.replacement_sort.
