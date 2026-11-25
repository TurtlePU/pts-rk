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
From PTSrk.SelfConsistency Require Import ArithmeticStandardDataBudget ArithmeticFixedStandardRecovery.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticNormalizedModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticUniformStandardBound ArithmeticRawNormalRecoverySyntax ArithmeticConstructedStandardReadbackSyntax ArithmeticNormalizedProgram.
Module ArithmeticStandardReadbackBudget.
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

Definition carrier n t j:=Add (ArithmeticStandardRecoveryCapacity.limit n t j)
 (ArithmeticRawNormalRecoverySyntax.limit (scope_query n t j)).
Lemma carrier_rename n t j rho : rename_term rho (carrier n t j)=carrier (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold carrier;cbn [rename_term];rewrite ArithmeticStandardRecoveryCapacity.limit_rename,ArithmeticRawNormalRecoverySyntax.limit_rename,scope_query_rename;reflexivity. Qed.
Lemma carrier_subst n t j sigma : subst_term sigma (carrier n t j)=carrier (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold carrier;cbn [subst_term];rewrite ArithmeticStandardRecoveryCapacity.limit_subst,ArithmeticRawNormalRecoverySyntax.limit_subst,scope_query_subst;reflexivity. Qed.
Definition standard_cover G n t j : derives G (Le (ArithmeticStandardRecoveryCapacity.limit n t j) (carrier n t j)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition normal_cover G n t j : derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (scope_query n t j)) (carrier n t j)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition inputs (f:nat->term):=And (ArithmeticUniformStandardBound.inputs f)
 (ArithmeticNormalizedFacts.fact (f 3) (Succ (f 2)) ArithmeticNormalizedProgram.Normal [f 8;f 11]).
Definition output (f:nat->term):=ArithmeticConstructedStandardReadbackSyntax.package (carrier (f 8) (f 9) (f 10)) (f 8) (f 9) (f 11).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula];rewrite ArithmeticUniformStandardBound.inputs_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun z=>rename_term rho (f z)).
Proof. unfold output;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,carrier_rename;reflexivity. Qed.
Definition syntax_bound n t j:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound (carrier n t j).
Definition normal_bound n t j:=ArithmeticConstructedStandardReadbackSyntax.normal_bound (carrier n t j).
Definition storage n t j:=ArithmeticConstructedStandardReadbackSyntax.storage (carrier n t j).
Lemma syntax_bound_rename n t j rho : rename_term rho (syntax_bound n t j)=syntax_bound (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold syntax_bound;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,carrier_rename;reflexivity. Qed.
Lemma syntax_bound_subst n t j sigma : subst_term sigma (syntax_bound n t j)=syntax_bound (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold syntax_bound;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_subst,carrier_subst;reflexivity. Qed.
Lemma normal_bound_rename n t j rho : rename_term rho (normal_bound n t j)=normal_bound (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold normal_bound;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename,carrier_rename;reflexivity. Qed.
Lemma normal_bound_subst n t j sigma : subst_term sigma (normal_bound n t j)=normal_bound (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold normal_bound;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_subst,carrier_subst;reflexivity. Qed.
Lemma storage_rename n t j rho : rename_term rho (storage n t j)=storage (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold storage;rewrite ArithmeticConstructedStandardReadbackSyntax.storage_rename,carrier_rename;reflexivity. Qed.
Lemma storage_subst n t j sigma : subst_term sigma (storage n t j)=storage (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold storage;rewrite ArithmeticConstructedStandardReadbackSyntax.storage_subst,carrier_subst;reflexivity. Qed.
Lemma output_bounded f : bounded (output f).
Proof. apply ArithmeticConstructedStandardReadbackSyntax.package_bounded. Qed.
End ArithmeticStandardReadbackBudget.
Print Assumptions ArithmeticStandardReadbackBudget.standard_cover.
Print Assumptions ArithmeticStandardReadbackBudget.normal_cover.
