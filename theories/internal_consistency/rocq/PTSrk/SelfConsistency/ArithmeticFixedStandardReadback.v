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
From PTSrk.SelfConsistency Require Import ArithmeticStandardReadbackBudget ArithmeticRawNormalRecovery ArithmeticConstructedStandardReadback ArithmeticCommonStandardChain ArithmeticHistoryStandardOutput ArithmeticStandardChainSyntax ArithmeticFiniteSetActions.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedStandardReadback ArithmeticUniformReadbackRecovery ArithmeticReadbackRecoveryBounds ArithmeticWitnessAssignments ArithmeticTermTowerBounds.
Module ArithmeticFixedStandardReadback.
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

Import ArithmeticStandardReadbackBudget.ArithmeticStandardReadbackBudget.
Definition destination_bound n t j:=ArithmeticReadbackRecoveryBounds.destination (normal_bound n t j) (normal_bound n t j).
Definition normalized_bound n t j:=ArithmeticReadbackRecoveryBounds.normal (normal_bound n t j) (normal_bound n t j).
Lemma destination_bound_rename n t j rho : rename_term rho (destination_bound n t j)=destination_bound (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold destination_bound;rewrite ArithmeticReadbackRecoveryBounds.destination_rename,normal_bound_rename;reflexivity. Qed.
Lemma destination_bound_subst n t j sigma : subst_term sigma (destination_bound n t j)=destination_bound (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold destination_bound;rewrite ArithmeticReadbackRecoveryBounds.destination_subst,normal_bound_subst;reflexivity. Qed.
Lemma normalized_bound_rename n t j rho : rename_term rho (normalized_bound n t j)=normalized_bound (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold normalized_bound;rewrite ArithmeticReadbackRecoveryBounds.normal_rename,normal_bound_rename;reflexivity. Qed.
Lemma normalized_bound_subst n t j sigma : subst_term sigma (normalized_bound n t j)=normalized_bound (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold normalized_bound;rewrite ArithmeticReadbackRecoveryBounds.normal_subst,normal_bound_subst;reflexivity. Qed.
Definition result n t j u (W U:term) Z Q:=exists_block 1 (normal_bound n t j)
 (ArithmeticNormalizedFacts.fact (up 1 Q) (Succ (up 1 Z)) ArithmeticNormalizedProgram.ReadN [up 1 n;up 1 t;Var 0;up 1 u]).
Lemma result_rename n t j u W U Z Q rho : rename_formula rho (result n t j u W U Z Q)=result (rename_term rho n) (rename_term rho t) (rename_term rho j) (rename_term rho u) (rename_term rho W) (rename_term rho U) (rename_term rho Z) (rename_term rho Q).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,normal_bound_rename,ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term];rewrite !up_rename;reflexivity. Qed.
Definition with_point G n t j u W U Z Q R N d
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination_bound n t j) W))
 (CZ:derives G (Le (normalized_bound n t j) Z))
 (HP:derives G (ArithmeticConstructedStandardReadbackSyntax.point (carrier n t j) n t u R N d)) :
 derives G (result n t j u W U Z Q).
Proof.
 pose proof (and_left _ _ _ HP) as MR.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MN.
 pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HF.
 assert (fields:forall k,derives G (Le (nth k [n;t;d;u] Zero) (normal_bound n t j))).
 { intro k;apply reflects;exact (ArithmeticCheckerFacts.field_bound G N (Succ (normal_bound n t j))
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;u] k HF). }
 pose proof (ArithmeticUniformReadbackRecovery.recover G (syntax_bound n t j) R (normal_bound n t j) N
 (normal_bound n t j) (normal_bound n t j) W U Z Q true n t d u MR MN MU MQ CW CZ HF
 (fields 0) (fields 1) (fields 2) (fields 3)) as RF.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>d)).
 - intros k HK;exact (fields 2).
 - unfold ArithmeticNormalizedFacts.fact;rewrite ArithmeticCheckerFacts.fact_subst;cbn [map subst_term];rewrite !assign_up;exact RF.
Defined.
Definition from_package G n t j u W U Z Q
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination_bound n t j) W))
 (CZ:derives G (Le (normalized_bound n t j) Z))
 (HP:derives G (ArithmeticConstructedStandardReadbackSyntax.package (carrier n t j) n t u)) :
 derives G (result n t j u W U Z Q).
Proof.
 pose proof (push 3 (storage n t j) G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
 pose proof (push 3 (storage n t j) G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (push 3 (storage n t j) G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite destination_bound_rename in PW.
 pose proof (push 3 (storage n t j) G _ CZ) as PZ;unfold raise in PZ;cbn [rename_formula] in PZ;rewrite normalized_bound_rename in PZ.
 unfold ArithmeticConstructedStandardReadbackSyntax.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP];unfold raise;rewrite result_rename.
 eapply (with_point _ (up 3 n) (up 3 t) (up 3 j) (up 3 u) (up 3 W) (up 3 U) (up 3 Z) (up 3 Q) (Var 2) (Var 1) (Var 0));
 [apply under;exact PU|apply under;exact PQ|apply under;exact PW|apply under;exact PZ|].
 unfold up;rewrite <-carrier_rename;apply here.
Defined.
Definition construct G f W U Z Q (HI:derives G (inputs f))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (destination_bound (f 8) (f 9) (f 10)) W))
 (CZ:derives G (Le (normalized_bound (f 8) (f 9) (f 10)) Z)) :
 derives G (result (f 8) (f 9) (f 10) (f 11) W U Z Q).
Proof. eapply from_package;[exact MU|exact MQ|exact CW|exact CZ|exact (ArithmeticBoundedStandardReadback.construct G f HI)]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 16
 (Imp (inputs (fun z=>Var (15-z)))
 (Imp (model (Var 3) (Var 2) (Succ (Var 3)))
 (Imp (ArithmeticNormalizedFacts.model (Var 1) (Var 2) (Succ (Var 3)) (Var 0) (Succ (Var 1)))
 (Imp (Le (destination_bound (Var 7) (Var 6) (Var 5)) (Var 3))
 (Imp (Le (normalized_bound (Var 7) (Var 6) (Var 5)) (Var 1))
 (result (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 16 apply all_intro;do 5 apply imp_intro.
 eapply (construct _ (fun z=>Var (15-z)) (Var 3) (Var 2) (Var 1) (Var 0));repeat first [apply here|apply under]. Defined.
Definition limit n t j:=Add (destination_bound n t j) (Add (normalized_bound n t j) (normal_bound n t j)).
Lemma limit_subst n t j sigma : subst_term sigma (limit n t j)=limit (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold limit;cbn [subst_term];rewrite destination_bound_subst,normalized_bound_subst,normal_bound_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0) (Var 1) (Var 2)).
Definition tower_bound G A n t j (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HJ:derives G (Le j A)) :
 derives G (Le (limit n t j) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 pose (sigma:=fun z=>match z with 0=>n|1=>t|_=>j end).
 assert (HB:forall z,derives G (Le (sigma z) A)) by (intros [|[|z]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0) (Var 1) (Var 2)) G sigma A HB) as HR.
 rewrite limit_subst in HR;exact HR.
Defined.
End ArithmeticFixedStandardReadback.
Print Assumptions ArithmeticFixedStandardReadback.closed.
Print Assumptions ArithmeticFixedStandardReadback.tower_bound.
