(** A syntax-computed, fixed tower-height allowance for counted paths and
+    endpoint scope recovery. The step count remains a data value, never a height. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticUniformPathEnvelope ArithmeticNormalizedModelExistence.
From PTSrk.SelfConsistency Require Import ArithmeticUniformHeadPathBound ArithmeticFixedHeadPathScope ArithmeticTermTowerBounds.
Module ArithmeticHeadPathDataBounds.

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
Import ArithmeticUniformPathEnvelope.ArithmeticUniformPathEnvelope.
Definition limit n t j:=Add (Exp (exponent n t j)) (ArithmeticFixedHeadPathScope.capacity n t j).
Lemma limit_rename n t j rho : rename_term rho (limit n t j)=
 limit (rename_term rho n) (rename_term rho t) (rename_term rho j).
Proof. unfold limit;cbn [rename_term];rewrite exponent_rename,ArithmeticFixedHeadPathScope.capacity_rename;reflexivity. Qed.
Lemma limit_subst n t j sigma : subst_term sigma (limit n t j)=
 limit (subst_term sigma n) (subst_term sigma t) (subst_term sigma j).
Proof. unfold limit;cbn [subst_term];rewrite exponent_subst,ArithmeticFixedHeadPathScope.capacity_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (limit (Var 0) (Var 1) (Var 2)).
Definition tower_bound G A n t j (HN:derives G (Le n A)) (HT:derives G (Le t A))
 (HJ:derives G (Le j A)) : derives G (Le (limit n t j) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 pose (s:=fun i=>match i with 0=>n|1=>t|_=>j end).
 assert (HB:forall i,derives G (Le (s i) A)) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (limit (Var 0) (Var 1) (Var 2)) G s A HB) as HX;
 rewrite limit_subst in HX;exact HX.
Defined.
Definition path_bound G B R N T P H n t j u A
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (HS:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticHeadPathProgram.fact P H n t j u))
 (HN:derives G (Le n A)) (HT:derives G (Le t A)) (HJ:derives G (Le j A)) :
 derives G (Le u (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof.
 eapply transitive;[|eapply tower_bound;[exact HN|exact HT|exact HJ]].
 eapply transitive;[|apply extend_right].
 eapply transitive;[apply extend_right|].
 exact (ArithmeticUniformHeadPathBound.bounded G B R N T P H n t j u MR MN MH HS HF).
Defined.
Definition scope_capacity G A n t j (HN:derives G (Le n A)) (HT:derives G (Le t A))
 (HJ:derives G (Le j A)) : derives G
 (Le (ArithmeticFixedHeadPathScope.capacity n t j) (ArithmeticTermTowerBounds.iterate fixed_height A)).
Proof. eapply transitive;[apply extend_left|eapply tower_bound;[exact HN|exact HT|exact HJ]]. Defined.
Definition inputs (f:nat->term):=And (ArithmeticUniformPathEnvelope.inputs f)
 (And (Le (f 6) (f 10)) (And (Le (f 7) (f 10)) (Le (f 8) (f 10)))).
Definition output (f:nat->term):=Le (f 9) (ArithmeticTermTowerBounds.iterate fixed_height (f 10)).
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof.
 pose proof (and_left _ _ _ HI) as HA;pose proof (and_right _ _ _ HI) as HB.
 eapply (path_bound G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10));
 [eapply and_left;exact HA|eapply and_left;eapply and_right;exact HA|
 eapply and_left;do 2 eapply and_right;exact HA|eapply and_left;do 3 eapply and_right;exact HA|
 do 4 eapply and_right;exact HA|eapply and_left;exact HB|eapply and_left;eapply and_right;exact HB|do 2 eapply and_right;exact HB].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (inputs (fun i=>Var (10-i))) (output (fun i=>Var (10-i)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticHeadPathDataBounds.
Eval vm_compute in ArithmeticHeadPathDataBounds.fixed_height.
Print Assumptions ArithmeticHeadPathDataBounds.closed.
