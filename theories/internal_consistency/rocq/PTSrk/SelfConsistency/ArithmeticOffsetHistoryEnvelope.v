(** Reuse uniform history bounds at independent operational and structural offsets. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticOffsetEnvelopes ArithmeticUniformHistoryCeiling.
Module ArithmeticOffsetHistoryEnvelope.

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
Definition node_models_limit G B R N T M Q C H A D
 (HM:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H D))
 (HA:derives G (Le A D)) : derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H A).
Proof.
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;do 3 eapply and_right;exact HM|].
 eapply transitive;[|do 4 eapply and_right;exact HM].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HA|apply reflexive].
Defined.
Definition node_input G C H b p t (HT:derives G (ArithmeticNormalNodeEnvelope.entry C H b p t)) :
 derives G (ArithmeticNormalNodeEnvelope.entry C H (ArithmeticOffsetEnvelopes.node_seed b p) Zero t).
Proof. eapply ArithmeticBoundedTermNodes.enlarge;[|exact HT].
 eapply right_equality;[apply symmetry,ArithmeticOffsetEnvelopes.node_initial|apply reflexive]. Defined.
Definition code_input G B R K S e q n t (HE:derives G (entry B R K S e q n t)) :
 derives G (entry B R K S (value K S e q) Zero n t).
Proof. apply and_intro;[eapply and_left;exact HE|].
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticAffineIterationEnvelope.initial|eapply and_right;exact HE]. Defined.
Definition output B R C H K S b e p q h n u:=And
 (ArithmeticNormalNodeEnvelope.entry C H b (Add p h) u)
 (entry B R K S e (Succ (Add q h)) n u).
Lemma output_rename B R C H K S b e p q h n u rho : rename_formula rho (output B R C H K S b e p q h n u)=
 output (rename_term rho B) (rename_term rho R) (rename_term rho C) (rename_term rho H)
 (rename_term rho K) (rename_term rho S) (rename_term rho b) (rename_term rho e)
 (rename_term rho p) (rename_term rho q) (rename_term rho h) (rename_term rho n) (rename_term rho u).
Proof. unfold output;cbn [rename_formula];rewrite ArithmeticNormalNodeEnvelope.entry_rename,entry_rename;reflexivity. Qed.
Lemma output_subst B R C H K S b e p q h n u sigma : subst_formula sigma (output B R C H K S b e p q h n u)=
 output (subst_term sigma B) (subst_term sigma R) (subst_term sigma C) (subst_term sigma H)
 (subst_term sigma K) (subst_term sigma S) (subst_term sigma b) (subst_term sigma e)
 (subst_term sigma p) (subst_term sigma q) (subst_term sigma h) (subst_term sigma n) (subst_term sigma u).
Proof. unfold output;cbn [subst_formula];rewrite ArithmeticNormalNodeEnvelope.entry_subst,entry_subst;reflexivity. Qed.
Definition result_bound G B R N T M Q C H K S b e p q h J L n t u
 (MN:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b J)))
 (MC:derives G (models B R N T M Q C H K S (value K S e L)))
 (HN:derives G (Le (Add n S) K))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b J) S))
 (HP:derives G (Le (Add p h) J))
 (HQ:derives G (Le (Succ (Add q h)) L))
 (HH:derives G (result M Q n t u h))
 (HT:derives G (ArithmeticNormalNodeEnvelope.entry C H b p t))
 (HE:derives G (entry B R K S e q n t)) : derives G (output B R C H K S b e p q h n u).
Proof.
 pose proof (ArithmeticOffsetEnvelopes.node_ceiling G b p h J HP) as BN.
 pose proof (ArithmeticOffsetEnvelopes.code_ceiling G (rate K S) e q h L HQ) as BE.
 pose proof (ArithmeticUniformHistoryCeiling.result_bound G B R N T M Q C H K S
 (ArithmeticOffsetEnvelopes.node_seed b p) (value K S e q) h n t u
 (node_models_limit G B R N T M Q C H _ _ MN BN)
 (ArithmeticUniformHistoryCeiling.code_models_narrow G B R N T M Q C H K S _ _ MC BE)
 HN (transitive G _ _ _ BN HB) HH (node_input G C H b p t HT) (code_input G B R K S e q n t HE)) as OUT.
 apply and_intro.
 - eapply ArithmeticBoundedTermNodes.enlarge;[|eapply and_left;exact OUT].
   eapply right_equality;[apply ArithmeticOffsetEnvelopes.node_composition|apply reflexive].
 - apply and_intro;[eapply and_left;eapply and_right;exact OUT|].
   eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticOffsetEnvelopes.code_composition|eapply and_right;eapply and_right;exact OUT].
Defined.
Definition inputs (f:nat->term):=
 And (ArithmeticNormalNodeEnvelope.models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (ArithmeticQuadraticEnvelope.value (f 10) (f 15)))
 (And (models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (value (f 8) (f 9) (f 11) (f 16)))
 (And (Le (Add (f 17) (f 9)) (f 8))
 (And (Le (ArithmeticQuadraticEnvelope.value (f 10) (f 15)) (f 9))
 (And (Le (Add (f 12) (f 14)) (f 15))
 (And (Le (Succ (Add (f 13) (f 14))) (f 16))
 (And (result (f 4) (f 5) (f 17) (f 18) (f 19) (f 14))
 (And (ArithmeticNormalNodeEnvelope.entry (f 6) (f 7) (f 10) (f 12) (f 18))
 (entry (f 0) (f 1) (f 8) (f 9) (f 11) (f 13) (f 17) (f 18))))))))).
Definition conclusion (f:nat->term):=output (f 0) (f 1) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 17) (f 19).
Definition construct G f (HI:derives G (inputs f)) : derives G (conclusion f).
Proof. eapply (result_bound G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) (f 14) (f 15) (f 16) (f 17) (f 18) (f 19));
 [eapply and_left;do 0 eapply and_right;exact HI|eapply and_left;do 1 eapply and_right;exact HI|eapply and_left;do 2 eapply and_right;exact HI|eapply and_left;do 3 eapply and_right;exact HI|eapply and_left;do 4 eapply and_right;exact HI|eapply and_left;do 5 eapply and_right;exact HI|eapply and_left;do 6 eapply and_right;exact HI|eapply and_left;do 7 eapply and_right;exact HI|do 8 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 20 (Imp (inputs (fun z=>Var (19-z))) (conclusion (fun z=>Var (19-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 20 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticOffsetHistoryEnvelope.
Print Assumptions ArithmeticOffsetHistoryEnvelope.closed.
