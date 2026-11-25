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
Module ArithmeticUniformStandardBound.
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
Definition inputs (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHeadPathProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (ArithmeticStandardProgram.model (f 6) (f 5) (Succ (f 4)) (f 7))
 (And (fact (f 1) (Succ (f 0)) Scope [f 8;f 9])
 (ArithmeticStandardProgram.fact (f 6) (f 7) (f 8) (f 9) (f 10) (f 11)))))).
Definition output (f:nat->term):=ArithmeticPairEnvelope.envelope (exponent (f 8) (f 9) (f 10)) (f 11).
Definition carrier (f:nat->term):=ArithmeticStandardRecoveryCapacity.limit (f 8) (f 9) (f 10).
Lemma carrier_rename f rho : rename_term rho (carrier f)=carrier (fun z=>rename_term rho (f z)).
Proof. unfold carrier;exact (ArithmeticStandardRecoveryCapacity.limit_rename (f 8) (f 9) (f 10) rho). Qed.
Definition original (f:nat->term) U:=model (carrier f) U (Succ (carrier f)).
Definition normal (f:nat->term) U Q:=ArithmeticNormalizedFacts.model (carrier f) U (Succ (carrier f)) Q (Succ (carrier f)).
Definition path (f:nat->term) Q D:=ArithmeticHeadPathProgram.model (carrier f) Q (Succ (carrier f)) D.
Definition standard (f:nat->term) D X:=ArithmeticStandardProgram.model (carrier f) D (Succ (carrier f)) X.
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,fact_rename,ArithmeticStandardProgram.fact_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun z=>rename_term rho (f z)).
Proof. unfold output;rewrite ArithmeticCallEnvelope.envelope_rename,exponent_rename;reflexivity. Qed.
Lemma original_rename f U rho : rename_formula rho (original f U)=original (fun z=>rename_term rho (f z)) (rename_term rho U).
Proof. unfold original;rewrite model_rename;cbn [rename_term];rewrite !carrier_rename;reflexivity. Qed.
Lemma normal_rename f U Q rho : rename_formula rho (normal f U Q)=normal (fun z=>rename_term rho (f z)) (rename_term rho U) (rename_term rho Q).
Proof. unfold normal;rewrite ArithmeticNormalizedFacts.model_rename;cbn [rename_term];rewrite !carrier_rename;reflexivity. Qed.
Lemma path_rename f Q D rho : rename_formula rho (path f Q D)=path (fun z=>rename_term rho (f z)) (rename_term rho Q) (rename_term rho D).
Proof. unfold path;rewrite ArithmeticHeadPathProgram.model_rename;cbn [rename_term];rewrite !carrier_rename;reflexivity. Qed.
Lemma standard_rename f D X rho : rename_formula rho (standard f D X)=standard (fun z=>rename_term rho (f z)) (rename_term rho D) (rename_term rho X).
Proof. unfold standard;rewrite ArithmeticStandardProgram.model_rename;cbn [rename_term];rewrite !carrier_rename;reflexivity. Qed.
Definition with_models G f U Q D X (HI:derives G (inputs f))
 (MU:derives G (original f U)) (MQ:derives G (normal f U Q))
 (MD:derives G (path f Q D)) (MX:derives G (standard f D X)) : derives G (output f).
Proof.
 eapply and_left;eapply (ArithmeticStandardRecoveryCapacity.recover G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (carrier f) U Q D X (f 8) (f 9) (f 10) (f 11));
 [eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|eapply and_left;do 2 eapply and_right;exact HI|eapply and_left;do 3 eapply and_right;exact HI|eapply and_left;do 4 eapply and_right;exact HI|do 5 eapply and_right;exact HI|exact MU|exact MQ|exact MD|exact MX|apply reflexive].
Defined.
Definition after_path G f U Q D (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MQ:derives G (normal f U Q))
 (MD:derives G (path f Q D))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite normal_rename in PMQ.
 pose proof (renaming _ _ Datatypes.S MD) as PMD;rewrite path_rename in PMD.
 pose proof (ArithmeticStandardProgram.exists_model G (carrier f) D (Succ (carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (with_models _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Q) (shift_term D) (Var 0));
 [relax PI|relax PMU|relax PMQ|relax PMD|eapply and_right;apply here].
Defined.
Definition after_normal G f U Q (HI:derives G (inputs f))
 (MU:derives G (original f U))
 (MQ:derives G (normal f U Q))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite normal_rename in PMQ.
 pose proof (ArithmeticHeadPathProgram.exists_model G (carrier f) Q (Succ (carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_path _ (fun z=>shift_term (f z)) (shift_term U) (shift_term Q) (Var 0));
 [relax PI|relax PMU|relax PMQ|eapply and_right;apply here].
Defined.
Definition after_original G f U (HI:derives G (inputs f))
 (MU:derives G (original f U))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S MU) as PMU;rewrite original_rename in PMU.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (carrier f) U (Succ (carrier f)) (Succ (carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_normal _ (fun z=>shift_term (f z)) (shift_term U) (Var 0));
 [relax PI|relax PMU|eapply and_right;apply here].
Defined.
Definition construct G f  (HI:derives G (inputs f))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (carrier f) (Succ (carrier f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;rewrite !carrier_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite output_rename.
 eapply (after_original _ (fun z=>shift_term (f z))  (Var 0));
 [relax PI|eapply and_right;apply here].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 12
 (Imp (inputs (fun z=>Var (11-z))) (output (fun z=>Var (11-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;apply imp_intro,construct,here. Defined.
Definition bounded G B R N T P H V S n t j u
 (MR:derives G (model B R (Succ B)))
 (MN:derives G (ArithmeticNormalizedFacts.model N R (Succ B) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model P T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model V H (Succ P) S))
 (SC:derives G (fact R (Succ B) Scope [n;t]))
 (HF:derives G (ArithmeticStandardProgram.fact V S n t j u)) :
 derives G (ArithmeticPairEnvelope.envelope (exponent n t j) u).
Proof.
 eapply (construct G (fun z=>match z with 0=>B|1=>R|2=>N|3=>T|4=>P|5=>H|6=>V|7=>S|8=>n|9=>t|10=>j|_=>u end)).
 apply and_intro;[exact MR|apply and_intro;[exact MN|apply and_intro;[exact MH|apply and_intro;[exact MS|apply and_intro;[exact SC|exact HF]]]]].
Defined.
End ArithmeticUniformStandardBound.
Print Assumptions ArithmeticUniformStandardBound.closed.
Print Assumptions ArithmeticUniformStandardBound.bounded.
