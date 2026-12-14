(** Consume bounded-length histories without retaining their temporary length/table witnesses. *)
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
Module ArithmeticUniformHistoryCeiling.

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
Definition node_models_narrow G B R N T M Q C H b i j
 (HM:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b j)))
 (HI:derives G (Le i j)) :
 derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b i)).
Proof.
 apply and_intro;[eapply and_left;exact HM|].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;do 3 eapply and_right;exact HM|].
 eapply transitive;[|do 4 eapply and_right;exact HM].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact HI]|apply reflexive].
Defined.
Definition scope_head_monotone G K A D (HA:derives G (Le A D)) :
 derives G (Le (ArithmeticSubstitutionCodeSetup.scope_head K A) (ArithmeticSubstitutionCodeSetup.scope_head K D)).
Proof.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticExponentLaws.monotone;exact HA|apply reflexive].
Defined.
Definition scope_capacity_monotone G A D (HA:derives G (Le A D)) :
 derives G (Le (ArithmeticScopeModelRecovery.capacity A) (ArithmeticScopeModelRecovery.capacity D)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact HA|apply ArithmeticNumericEnvelopes.head_monotone;exact HA]. Defined.
Definition code_models_narrow G B R N T M Q C H K S A D
 (HM:derives G (models B R N T M Q C H K S D))
 (HA:derives G (Le A D)) : derives G (models B R N T M Q C H K S A).
Proof.
 pose proof (and_left _ _ _ HM) as HR.
 apply and_intro.
 - apply and_intro;[eapply and_left;exact HR|].
 apply and_intro;[eapply and_left;eapply and_right;exact HR|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact HR|].
 apply and_intro;[|do 4 eapply and_right;exact HR].
 eapply transitive;[apply scope_head_monotone;exact HA|eapply and_left;do 3 eapply and_right;exact HR].
 - apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[eapply and_left;do 2 eapply and_right;exact HM|].
 eapply transitive;[apply scope_capacity_monotone,scope_head_monotone;exact HA|do 3 eapply and_right;exact HM].
Defined.
Definition output B R C H K S b e j n t:=
 And (ArithmeticNormalNodeEnvelope.entry C H b j t) (entry B R K S e j n t).
Lemma output_rename B R C H K S b e j n t rho : rename_formula rho (output B R C H K S b e j n t)=
 output (rename_term rho B) (rename_term rho R) (rename_term rho C) (rename_term rho H)
 (rename_term rho K) (rename_term rho S) (rename_term rho b) (rename_term rho e)
 (rename_term rho j) (rename_term rho n) (rename_term rho t).
Proof. unfold output;cbn [rename_formula];rewrite ArithmeticNormalNodeEnvelope.entry_rename,entry_rename;reflexivity. Qed.
Lemma output_subst B R C H K S b e j n t sigma : subst_formula sigma (output B R C H K S b e j n t)=
 output (subst_term sigma B) (subst_term sigma R) (subst_term sigma C) (subst_term sigma H)
 (subst_term sigma K) (subst_term sigma S) (subst_term sigma b) (subst_term sigma e)
 (subst_term sigma j) (subst_term sigma n) (subst_term sigma t).
Proof. unfold output;cbn [subst_formula];rewrite ArithmeticNormalNodeEnvelope.entry_subst,entry_subst;reflexivity. Qed.
Definition history_bound G B R N T M Q C H K S b e j n l L t u
 (MN:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b j)))
 (MC:derives G (models B R N T M Q C H K S (value K S e j)))
 (HN:derives G (Le (Add n S) K))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b j) S))
 (HL:derives G (Le l j))
 (HH:derives G (history M Q n t u l L))
 (HT:derives G (ArithmeticNormalNodeEnvelope.entry C H b Zero t))
 (HE:derives G (entry B R K S e Zero n t)) : derives G (output B R C H K S b e j n u).
Proof.
 pose proof (node_models_narrow G B R N T M Q C H b l j MN HL) as ML.
 assert (EL:derives G (Le (value K S e l) (value K S e j)))
 by (apply ArithmeticAffineIterationEnvelope.monotone;exact HL).
 apply and_intro.
 - eapply ArithmeticBoundedTermNodes.enlarge;
 [apply ArithmeticQuadraticEnvelope.monotone;[apply reflexive|exact HL]|].
 eapply ArithmeticNormalHistoryNodes.endpoint;[exact ML|exact HH|exact HT].
 - pose proof (ArithmeticNormalHistoryCodes.endpoint G B R N T M Q C H K S b e n L l t u
 (code_models_narrow G B R N T M Q C H K S (value K S e l) (value K S e j) MC EL) ML HN
 (ArithmeticOrderDeductions.transitive G _ _ _
 (ArithmeticQuadraticEnvelope.monotone G b b l j (reflexive G b) HL) HB) HH HT HE) as HU.
 apply and_intro;[eapply and_left;exact HU|].
 eapply ArithmeticCallEnvelope.enlarge;[exact EL|eapply and_right;exact HU].
Defined.
Definition result_bound G B R N T M Q C H K S b e j n t u
 (MN:derives G (ArithmeticNormalNodeEnvelope.models B R N T M Q C H (ArithmeticQuadraticEnvelope.value b j)))
 (MC:derives G (models B R N T M Q C H K S (value K S e j)))
 (HN:derives G (Le (Add n S) K))
 (HB:derives G (Le (ArithmeticQuadraticEnvelope.value b j) S))
 (HH:derives G (result M Q n t u j))
 (HT:derives G (ArithmeticNormalNodeEnvelope.entry C H b Zero t))
 (HE:derives G (entry B R K S e Zero n t)) : derives G (output B R C H K S b e j n u).
Proof.
 pose proof (push 2 (storage M) G _ MN) as PMN;unfold raise in PMN;rewrite ArithmeticNormalNodeEnvelope.models_rename,ArithmeticQuadraticEnvelope.value_rename in PMN;try idtac.
 pose proof (push 2 (storage M) G _ MC) as PMC;unfold raise in PMC;rewrite models_rename,value_rename in PMC;try idtac.
 pose proof (push 2 (storage M) G _ HN) as PHN;unfold raise in PHN;cbn [rename_formula rename_term] in PHN;try idtac.
 pose proof (push 2 (storage M) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula rename_term] in PHB;rewrite ArithmeticQuadraticEnvelope.value_rename in PHB;try idtac.
 pose proof (push 2 (storage M) G _ HT) as PHT;unfold raise in PHT;rewrite ArithmeticNormalNodeEnvelope.entry_rename in PHT;try idtac.
 pose proof (push 2 (storage M) G _ HE) as PHE;unfold raise in PHE;rewrite entry_rename in PHE;try idtac.
 unfold result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH];
 unfold raise;rewrite output_rename.
 eapply (history_bound _ (up 2 B) (up 2 R) (up 2 N) (up 2 T) (up 2 M) (up 2 Q)
 (up 2 C) (up 2 H) (up 2 K) (up 2 S) (up 2 b) (up 2 e) (up 2 j) (up 2 n)
 (Var 1) (Var 0) (up 2 t) (up 2 u));
 [relax PMN|relax PMC|relax PHN|relax PHB|eapply and_left;apply here|eapply and_right;apply here|relax PHT|relax PHE].
Defined.
End ArithmeticUniformHistoryCeiling.
Print Assumptions ArithmeticUniformHistoryCeiling.result_bound.
