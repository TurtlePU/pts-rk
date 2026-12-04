(** Fixed-height elementary bounds on actual counted head paths. All carriers
+    are auxiliary; the data bound uses only context, source and count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallBounds ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming
 ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax
 ArithmeticNormalStepProgram ArithmeticNormalNodeEnvelope ArithmeticQuadraticEnvelope
 ArithmeticBoundedTermNodes ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryRows.
From PTSrk.SelfConsistency Require Import ArithmeticUniformNormalCodeStep ArithmeticNormalHistoryNodes ArithmeticPairEnvelope ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalHistoryCodes ArithmeticExponentLaws ArithmeticCallEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionCodeSetup ArithmeticScopeModelRecovery ArithmeticNumericEnvelopes ArithmeticWeakTargetNodesSyntax ArithmeticStructuralCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticTermNodesProgram ArithmeticNormalizedProgram ArithmeticUniformHistoryCeiling ArithmeticHeadPathHistory ArithmeticHeadPathHistorySyntax ArithmeticHeadPathProgram ArithmeticTermNodesTotality ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedFacts ArithmeticOriginalModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticStandardRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticStandardDataBudget ArithmeticStandardRecoverySyntax ArithmeticStandardRecoveryConditions ArithmeticStandardRecoveryBudget.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundSyntax ArithmeticNumeralDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBoundModels.
Module ArithmeticStandardBoundInitialization.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticNormalHistorySyntax.ArithmeticNormalHistorySyntax ArithmeticNormalNodeEnvelope.ArithmeticNormalNodeEnvelope.
Import ArithmeticNormalHistoryNodeSyntax.ArithmeticNormalHistoryNodeSyntax.
Import ArithmeticUniformNormalCodeStep.ArithmeticUniformNormalCodeStep.
Import ArithmeticNormalHistoryCodeSyntax.ArithmeticNormalHistoryCodeSyntax.
Import ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticStandardDataBudget.ArithmeticStandardDataBudget.
Import ArithmeticStandardBoundSyntax.ArithmeticStandardBoundSyntax.
Import ArithmeticStandardBoundModels.ArithmeticStandardBoundModels.
Definition initial_time G t j r (HR:derives G (Le r t)) :
 derives G (Le (Add Zero (ArithmeticStandardBranchPotential.potential (nodes t j) j r)) (code_clock t j)).
Proof. eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
 apply ArithmeticAdditionOrder.right_monotone;exact HR. Defined.
Definition initial_state G f U Z H S Q D r
 (HR:derives G (Le r (f 15)))
 (FR:derives G (ArithmeticTermNodesProgram.fact (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D (f 15) r))
 (US:derives G (fact U (Succ (original_bound (f 0) (f 14) (f 15) (f 16))) Scope [f 14;f 15])) :
 derives G (ArithmeticStandardRecoverySyntax.state (parameters f U Z H S Q D) (f 14) (f 15) (f 16) r Zero Zero).
Proof.
 apply and_intro;[exact FR|apply and_intro].
 - eapply transitive;[exact HR|].
   eapply right_equality;[apply symmetry,ArithmeticQuadraticEnvelope.initial|].
   apply forget_successor,ArithmeticExponentLaws.lower.
 - apply and_intro.
   + apply and_intro;[exact US|].
     eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.initial|].
     apply forget_successor,ArithmeticExponentLaws.lower.
   + apply and_intro.
     * eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
     * apply and_intro;[apply initial_time;exact HR|].
       apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone;exact HR.
Defined.
Definition with_count G f U Z H S Q D r
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H)) (MS:derives G (standard f H S))
 (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D))
 (HR:derives G (Le r (f 15)))
 (FR:derives G (ArithmeticTermNodesProgram.fact (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D (f 15) r)) :
 derives G (output f).
Proof.
 pose proof (lifted G f U Z H S HI MU MZ MH MS) as LS.
 pose proof (ready G f U Z H S Q D HI MU MZ MH MS MQ MD) as RC.
 pose proof (initial_state G f U Z H S Q D r HR FR (and_left _ _ _ LS)) as ST.
 pose proof (ArithmeticStandardRecovery.recover G (parameters f U Z H S Q D) (f 17) (f 14) (f 15) (f 16) r Zero Zero RC (and_right _ _ _ LS) ST) as RO.
 assert (EN:derives G (ArithmeticPairEnvelope.envelope (exponent (f 14) (f 15) (f 16)) (f 17))).
 { eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.monotone;apply initial_time;exact HR|eapply and_right;eapply and_left;exact RO]. }
 apply and_intro;[exact EN|apply and_intro;[|eapply and_right;exact RO]].
 eapply ArithmeticScopeModelRecovery.recover;
 [exact MU|exact (destination_original G f HI)| |do 2 eapply and_left;exact RO|apply scope_bound;exact EN].
 eapply transitive;[apply extend_left|exact (destination_capacity G f HI)].
Defined.
Definition with_models G f U Z H S Q D
 (HI:derives G (inputs f)) (MU:derives G (original f U)) (MZ:derives G (normal f U Z))
 (MH:derives G (path f Z H)) (MS:derives G (standard f H S))
 (MQ:derives G (steps f Z Q)) (MD:derives G (counts f D)) : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite inputs_rename in PHI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MZ) as PMZ;rewrite normal_rename in PMZ.
 pose proof (renaming _ _ Datatypes.S MH) as PMH;rewrite path_rename in PMH.
 pose proof (renaming _ _ Datatypes.S MS) as PMS;rewrite standard_rename in PMS.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite steps_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S MD) as PMD;rewrite counts_rename in PMD.
 pose proof (lifted G f U Z H S HI MU MZ MH MS) as LS.
 pose proof (ArithmeticTermNodesTotality.total G
 (original_bound (f 0) (f 14) (f 15) (f 16)) U (count_bound (f 0) (f 4) (f 14) (f 15) (f 16)) D
 (f 14) (f 15) MU MD (extend_right G _ _) (and_left _ _ _ LS)) as EX.
 unfold ArithmeticTermNodesSyntax.result in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (with_count _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Z) (shift_term H) (shift_term S) (shift_term Q) (shift_term D) (Var 0));
 [relax PHI|relax PMU|relax PMZ|relax PMH|relax PMS|relax PMQ|relax PMD|eapply and_left;apply here|].
 unfold shift_term;rewrite <-count_bound_rename;do 2 eapply and_right;apply here.
Defined.
End ArithmeticStandardBoundInitialization.
Print Assumptions ArithmeticStandardBoundInitialization.initial_state.
Print Assumptions ArithmeticStandardBoundInitialization.with_models.
