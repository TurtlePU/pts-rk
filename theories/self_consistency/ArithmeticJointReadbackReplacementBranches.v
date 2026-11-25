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
From PTSrk.SelfConsistency Require Import ArithmeticJointReadbackFields ArithmeticJointReadbackLeaves ArithmeticJointReadbackVariables ArithmeticJointReadbackAtomic ArithmeticJointReadbackNeutral ArithmeticJointReadbackBinderCase ArithmeticJointReadbackApplicationCase ArithmeticJointReadbackApplicationExpansion ArithmeticJointReadbackBetaCase.
Module ArithmeticJointReadbackReplacementBranches.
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
Import ArithmeticJointReadbackFields.ArithmeticJointReadbackFields ArithmeticJointReadbackSyntax.ArithmeticJointReadbackSyntax.
Definition atomic_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P true r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_atomic G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 4 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 4 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 4 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (Var 1) (up 4 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (unary CVar (Var 2)) (up 4 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_atomic (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;unary CVar (Var 2);Var 3] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (Var 3) (up 4 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 4 P) true (up 4 r) (up 4 n) (up 4 k) (up 4 E) (up 4 F) (Var 1) (unary CVar (Var 2)) (Var 3) (up 4 x) (up 4 v) (up 4 w) (up 4 l) (up 4 s) (up 4 a) (up 4 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply ArithmeticJointReadbackAtomic.replacement_atomic;[relax PHM|relax PIH|relax PHB|exact IL].
Defined.
Definition lambda_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P true r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_lambda G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 7 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 7 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 7 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_lambda (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (binary TLam (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_lambda (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (binary CAbstraction (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_lambda (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;binary TLam (Var 1) (Var 2);binary CAbstraction (Var 3) (Var 4);binary TLam (Var 5) (Var 6)] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (binary TLam (Var 5) (Var 6)) (up 7 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 7 P) true (up 7 r) (up 7 n) (up 7 k) (up 7 E) (up 7 F) (binary TLam (Var 1) (Var 2)) (binary CAbstraction (Var 3) (Var 4)) (binary TLam (Var 5) (Var 6)) (up 7 x) (up 7 v) (up 7 w) (up 7 l) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply (ArithmeticJointReadbackBinderCase.replacement_binder _ _ true);[relax PHM|relax PIH|relax PHB|exact IL].
Defined.
Definition expand_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P true r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_expand G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadN [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 6 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 6 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 6 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 6 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (Var 1) (up 6 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (binary CConversion (Var 2) (Var 3)) (up 6 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_expand (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [Var 0;Var 1;binary CConversion (Var 2) (Var 3);Var 4] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (Var 4) (up 6 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 6 P) true (up 6 r) (up 6 n) (up 6 k) (up 6 E) (up 6 F) (Var 1) (binary CConversion (Var 2) (Var 3)) (Var 4) (up 6 x) (up 6 v) (up 6 w) (up 6 l) (up 6 s) (up 6 a) (up 6 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply ArithmeticJointReadbackReplacementExpansion.replacement_expand;[relax PHM|relax PIH|relax PHB|exact IL].
Defined.
Definition sort_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_sort G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 2 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 2 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 2 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_sort (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (unary TSort (Var 1)) (up 2 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_sort (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (atom TSort) (up 2 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_sort (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TSort (Var 1);atom TSort;unary TSort (Var 1)] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (unary TSort (Var 1)) (up 2 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 2 P) false (up 2 r) (up 2 n) (up 2 k) (up 2 E) (up 2 F) (unary TSort (Var 1)) (atom TSort) (unary TSort (Var 1)) (up 2 x) (up 2 v) (up 2 w) (up 2 l) (up 2 s) (up 2 a) (up 2 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply ArithmeticJointReadbackLeaves.replacement_sort;[relax PHM|exact IL].
Defined.
Definition variable_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_variable G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 2 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 2 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 2 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_variable (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (unary TVar (Var 1)) (up 2 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_variable (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (atom TVar) (up 2 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_variable (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;unary TVar (Var 1);atom TVar;unary TVar (Var 1)] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (unary TVar (Var 1)) (up 2 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 2 P) false (up 2 r) (up 2 n) (up 2 k) (up 2 E) (up 2 F) (unary TVar (Var 1)) (atom TVar) (unary TVar (Var 1)) (up 2 x) (up 2 v) (up 2 w) (up 2 l) (up 2 s) (up 2 a) (up 2 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply ArithmeticJointReadbackVariables.replacement_variable;[relax PHM|exact IL].
Defined.
Definition product_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_product G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 7 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 7 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 7 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_product (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (binary TPi (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_product (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (binary TPi (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_product (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TPi (Var 1) (Var 2);binary TPi (Var 3) (Var 4);binary TPi (Var 5) (Var 6)] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (binary TPi (Var 5) (Var 6)) (up 7 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 7 P) false (up 7 r) (up 7 n) (up 7 k) (up 7 E) (up 7 F) (binary TPi (Var 1) (Var 2)) (binary TPi (Var 3) (Var 4)) (binary TPi (Var 5) (Var 6)) (up 7 x) (up 7 v) (up 7 w) (up 7 l) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply (ArithmeticJointReadbackBinderCase.replacement_binder _ _ false);[relax PHM|relax PIH|relax PHB|exact IL].
Defined.
Definition application_branch G P h r n k E F t c N x v w l s a e
 (HM:derives G (conditions P)) (IH:derives G (before (property P) h))
 (HB:derives G (Le (bound l w s) h)) (HI:derives G (replacement P false r n k E F t c N x v w l s a e)) :
 branch ArithmeticNormalizedProgram.read_application G (normal_bound P) (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.ReadA [k;t;c;N]) (result P n x v (bound l w s)).
Proof.
 pose proof (push 7 (normal_bound P) G _ HM) as PHM;unfold ArithmeticQuantifierBlocks.raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 7 (normal_bound P) G _ IH) as PIH;unfold ArithmeticQuantifierBlocks.raise in PIH;rewrite before_rename,property_rename in PIH.
 pose proof (push 7 (normal_bound P) G _ HB) as PHB;unfold ArithmeticQuantifierBlocks.raise in PHB;cbn [rename_formula] in PHB;rewrite bound_rename in PHB.
 pose proof (push 7 (normal_bound P) G _ HI) as PHI;unfold ArithmeticQuantifierBlocks.raise in PHI;rewrite replacement_rename in PHI.
 unfold branch,ArithmeticQuantifierBlocks.raise;rewrite result_rename,bound_rename.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_application (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [k;t;c;N] 1 eq_refl (here _ _)) as ET;
 change (derives K (Eq (binary TApp (Var 1) (Var 2)) (up 7 t))) in ET end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_application (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [k;t;c;N] 2 eq_refl (here _ _)) as EC;
 change (derives K (Eq (binary TApp (Var 3) (Var 4)) (up 7 c))) in EC end.
 match goal with |-derives ?K _=>pose proof (argument K ArithmeticNormalizedProgram.read_application (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadA)
 [Var 0;binary TApp (Var 1) (Var 2);binary TApp (Var 3) (Var 4);binary TApp (Var 5) (Var 6)] [k;t;c;N] 3 eq_refl (here _ _)) as EN;
 change (derives K (Eq (binary TApp (Var 5) (Var 6)) (up 7 N))) in EN end.
 match goal with |-derives ?K _=>assert (IL:derives K (replacement (up_parameters 7 P) false (up 7 r) (up 7 n) (up 7 k) (up 7 E) (up 7 F) (binary TApp (Var 1) (Var 2)) (binary TApp (Var 3) (Var 4)) (binary TApp (Var 5) (Var 6)) (up 7 x) (up 7 v) (up 7 w) (up 7 l) (up 7 s) (up 7 a) (up 7 e))) by
 (eapply replacement_t_equal;[apply symmetry;exact ET|eapply replacement_c_equal;[apply symmetry;exact EC|eapply replacement_N_equal;[apply symmetry;exact EN|relax PHI]]]) end.
 eapply ArithmeticJointReadbackApplicationCase.replacement_application;[relax PHM|relax PIH|relax PHB|exact IL].
Defined.
End ArithmeticJointReadbackReplacementBranches.
Print Assumptions ArithmeticJointReadbackReplacementBranches.application_branch.
