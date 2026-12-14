(** Fixed models for mass-supported environment shifting. Only actual
    models and numeric capacities are premises. The environment length is
    the bounded induction parameter; no finite support graph is introduced. *)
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
Module ArithmeticJointReadbackApplicationPreparation.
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

Definition prepared P a e h n g u:=And
 (ArithmeticReadbackRawReserve.reserve (Succ Zero) (count_after a) h (count_log P))
 (And (ArithmeticReadbackRawReserve.reserve (rate P) (Succ (code_after P a e)) h (code_log P))
 (And (scope P n (binary TApp g u))
 (And (counted P (count_after a) (binary TApp g u)) (ArithmeticPairEnvelope.envelope (code_after P a e) (binary TApp g u))))).
Lemma prepared_rename P a e h n g u rho : rename_formula rho (prepared P a e h n g u)=prepared
 (rename_parameters rho P) (rename_term rho a) (rename_term rho e) (rename_term rho h)
 (rename_term rho n) (rename_term rho g) (rename_term rho u).
Proof. unfold prepared;cbn [rename_formula];rewrite !ArithmeticReadbackRawReserve.reserve_rename,
 scope_rename,counted_rename,ArithmeticCallEnvelope.envelope_rename,code_after_rename,!binary_rename;reflexivity. Qed.
Definition prepared_code G P a e h n g u (HP:derives G (prepared P a e h n g u)) :
 derives G (Le (binary TApp g u) (Exp (code_log P))).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 eapply ArithmeticCallEnvelope.enlarge;[|exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))))].
 apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ h _ (and_left _ _ _ (and_right _ _ _ HP))).
Defined.
Definition weak_prepare G P r n f d c F u j U v w l s q a e g b
 (HM:derives G (conditions P))
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e))
 (HB:derives G (Le (Succ b) s))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;f;d;g])) :
 derives G (updated P a e (Succ (bound l w b)) g).
Proof.
 pose proof (application_resources G P r n f (binary CConversion d c) F u j U v w l s q a e HI) as HC.
 pose proof (count_children G P AppNode a f u HM (application_count G P r n f (binary CConversion d c) F u j U v w l s q a e HI)) as TC.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n f u (original_model G P HM) (application_scope G P r n f (binary CConversion d c) F u j U v w l s q a e HI)) as SC.
 eapply weak_update;[exact HM|exact HC|exact (target_context_bound G P l w s a e n n HC)|exact (and_left _ _ _ TC)|exact (and_left _ _ _ SC)|exact HW| |].
 - exact (ArithmeticJointReadbackReplacementExpansion.edge_twice G P l w s a e n n b HC HB).
 - eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,first_bound|exact (application_code G P r n f (binary CConversion d c) F u j U v w l s q a e HI)].
Defined.

Definition node_prepare G P r n f d c F u j U v w l s q a e g b
 (HM:derives G (conditions P))
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e))
 (HW:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.WeakTarget [n;f;d;g]))
 (HU:derives G (updated P a e (Succ (bound l w b)) g)) :
 derives G (prepared P a e (bound l w b) n g u).
Proof.
 pose proof (application_resources G P r n f (binary CConversion d c) F u j U v w l s q a e HI) as HC.
 pose proof (count_children G P AppNode a f u HM (application_count G P r n f (binary CConversion d c) F u j U v w l s q a e HI)) as TC.
 pose proof (ArithmeticScopeViews.node_children G AppNode (syntax_bound P) (syntax_table P) n f u (original_model G P HM) (application_scope G P r n f (binary CConversion d c) F u j U v w l s q a e HI)) as SC.
 pose proof (and_left _ _ _ HU) as CR.
 pose proof (and_left _ _ _ (and_right _ _ _ HU)) as ER.
 pose proof (ArithmeticReadbackCountReserve.step G (twice a) (Succ (bound l w b)) (bound l w b) (count_log P) (reflexive G _) CR) as CN.
 assert (AS:derives G (Le (Exp (twice a)) (nodes P))) by
 (apply ArithmeticExponentLaws.monotone;exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (twice a) (Succ (bound l w b)) (count_log P) CR)).
 pose proof (ArithmeticReadbackStepReserve.advance G (rate P) (raw_cost P) (nodes P) (code_log P)
 (weak_exponent P a e) (Exp (twice a)) (Succ (bound l w b)) (bound l w b)
 (replacement_rate G P HM) AS (reflexive G _) ER) as EN.
 assert (EO:derives G (ArithmeticPairEnvelope.envelope (code_after P a e) (binary TApp g u))).
 { eapply ArithmeticCallEnvelope.enlarge;[apply pair_exponent,ArithmeticDigitBounds.positive|].
   apply (node_envelope G AppNode).
   - eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_small|].
     eapply transitive;[exact (common_source_envelope G P l w s a e n n HC)|apply ArithmeticReplacementCodeBudget.input_lower].
   - exact (updated_envelope G P a e (Succ (bound l w b)) g HU).
   - eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticReplacementCodeBudget.input_lower|].
     eapply ArithmeticRawExponentBudget.code_smaller;[apply forget_successor,second_bound|exact (application_code G P r n f (binary CConversion d c) F u j U v w l s q a e HI)]. }
 assert (BO:derives G (Le (binary TApp g u) (Exp (code_log P)))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   eapply ArithmeticCallEnvelope.enlarge;[|exact EO].
   apply forget_successor;exact (ArithmeticReadbackRawReserve.current G (rate P) _ (bound l w b) _ EN). }
 apply and_intro;[exact CN|apply and_intro;[exact EN|]].
 apply and_intro.
 - eapply (ArithmeticScopeConstructors.node G AppNode);[exact (original_model G P HM)| |exact (and_right _ _ _ SC)|].
   + exact (updated_scope G P a e (Succ (bound l w b)) n f d g HM (target_context_bound G P l w s a e n n HC) HW HU).
   + exact (scope_head G P n (binary TApp g u) HM (target_context_bound G P l w s a e n n HC) BO).
 - apply and_intro;[|exact EO].
   eapply (count_node G P AppNode);[exact HM|apply twice_floor;exact (common_count_floor G P l w s a e n n HC)| |exact (updated_count G P a e (Succ (bound l w b)) g HU)|].
   + eapply count_head;[exact HM|exact BO|].
     apply ArithmeticExponentLaws.monotone;exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (count_after a) (bound l w b) (count_log P) CN).
   + eapply ArithmeticBoundedTermNodes.enlarge;[apply ArithmeticExponentLaws.monotone,ArithmeticAdditionCancellation.extend_right|exact (and_right _ _ _ TC)].
Defined.

Definition child_inputs G P r n f d c F u j U v w l s q a e g b
 (HI:derives G (application P r n f (binary CConversion d c) F u j U v w l s q a e))
 (HB:derives G (Le (Succ b) s))
 (HR:derives G (read P ArithmeticNormalizedProgram.ReadN n g c F b))
 (HP:derives G (prepared P a e (bound l w b) n g u)) :
 derives G (application P r n g c F u j U v w l b q (count_after a) (code_after P a e)).
Proof.
 pose proof (application_resources G P r n f (binary CConversion d c) F u j U v w l s q a e HI) as HC.
 unfold application;apply and_intro.
 - eapply common_rebudget;[exact HC|apply forget_successor;exact HB| | |exact (and_left _ _ _ HP)|exact (and_left _ _ _ (and_right _ _ _ HP))].
   + eapply transitive;apply ArithmeticAdditionCancellation.extend_right.
   + eapply transitive;apply ArithmeticReplacementCodeBudget.input_lower.
 - apply and_intro;[exact HR|].
   apply and_intro;[exact (application_argument G P r n f (binary CConversion d c) F u j U v w l s q a e HI)|].
   apply and_intro;[exact (application_argument_mass G P r n f (binary CConversion d c) F u j U v w l s q a e HI)|].
   apply and_intro;[exact (application_source G P r n f (binary CConversion d c) F u j U v w l s q a e HI)|].
   apply and_intro;[exact (application_work G P r n f (binary CConversion d c) F u j U v w l s q a e HI)|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))|].
   apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))))|].
   apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))))|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackApplicationPreparation.
Print Assumptions ArithmeticJointReadbackApplicationPreparation.node_prepare.
Print Assumptions ArithmeticJointReadbackApplicationPreparation.child_inputs.
