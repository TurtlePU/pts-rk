(** Eliminate a temporary normality model and recover offset normal forms in
    prescribed target models. Destination capacities depend only on offset data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds
 ArithmeticNormalShift ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftCoherenceSyntax
 ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftZero ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetScopeOperations ArithmeticNormalOffsetSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticNormalOffset ArithmeticOffsetScope
 ArithmeticNormalizedModelExistence ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticInterchangeCarrier
 ArithmeticScopeModelRecovery ArithmeticRawNormalRecovery ArithmeticRawNormalRecoverySyntax
 ArithmeticAdditionCancellation ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticCallSyntax.
Module ArithmeticNormalOffsetTransfer.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds.ArithmeticNormalCallBounds
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup
 ArithmeticNormalOffsetSyntax.ArithmeticNormalOffsetSyntax.
Definition helper V O:=Add V (ArithmeticNormalOffset.limit O).
Definition data_bound O:=ArithmeticOffsetScopeOperations.limit O.
Definition syntax_bound O:=ArithmeticScopeModelRecovery.capacity (data_bound O).
Definition normal_bound O:=ArithmeticRawNormalRecoverySyntax.limit (data_bound O).
Lemma helper_rename V O f : rename_term f (helper V O)=helper (rename_term f V) (rename_term f O).
Proof. unfold helper;cbn [rename_term];rewrite ArithmeticNormalOffset.limit_rename;reflexivity. Qed.
Lemma data_rename O f : rename_term f (data_bound O)=data_bound (rename_term f O).
Proof. apply ArithmeticOffsetScopeOperations.limit_rename. Qed.
Lemma syntax_rename O f : rename_term f (syntax_bound O)=syntax_bound (rename_term f O).
Proof. unfold syntax_bound;rewrite ArithmeticScopeModelRecovery.capacity_rename,data_rename;reflexivity. Qed.
Lemma normal_rename O f : rename_term f (normal_bound O)=normal_bound (rename_term f O).
Proof. unfold normal_bound;rewrite ArithmeticRawNormalRecoverySyntax.limit_rename,data_rename;reflexivity. Qed.
Definition source_inclusion G P B
 (HM:derives G (conditions P))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P))) : derives G (Le B (completion_bound P)).
Proof. eapply transitive;[exact (ArithmeticOffsetScopeOperations.source_bound G P B HC)|
 apply ArithmeticInterchangeCarrier.carrier_bound;exact (completion_capacity G P HM)]. Defined.
Definition output_bound G P B A n k d t u
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HF:derives G (fact A (Succ B) Scope [n;t])) (HD:derives G (Le d B))
 (HU:derives G (renamed P k d t u)) :
 derives G (Le (invoke Scope [Add n d;u]) (data_bound (offset_bound P))).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply pair_monotone;[|apply reflexive]]].
 - apply ArithmeticAdditionOrder.monotone;
   [exact (ArithmeticOffsetScopeOperations.source_length G P B A n t HC HF)|
    eapply transitive;[exact HD|exact (ArithmeticOffsetScopeOperations.source_bound G P B HC)]].
 - exact (ArithmeticOffsetShiftCoherenceSyntax.renamed_field G P k d t u 3 HU).
Defined.
Definition with_model G q P B A C R V T W U Z Q X n k d t u
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MR:derives G (model C R (Succ C))) (CB:derives G (Le C B))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ C) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (MX:derives G (ArithmeticNormalizedFacts.model (helper V (offset_bound P))
  (completion_table P) (Succ (completion_bound P)) X (Succ (helper V (offset_bound P)))))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (data_bound (offset_bound P)) (completion_bound P)))
 (CW:derives G (Le (syntax_bound (offset_bound P)) W))
 (CZ:derives G (Le (normal_bound (offset_bound P)) Z))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HN:derives G (normal q V T n t)) (HD:derives G (Le d B)) (HU:derives G (renamed P k d t u)) :
 derives G (normal q Z Q (Add n d) u).
Proof.
 pose proof (completion_model G P HM) as MC.
 assert (N0:derives G (normal q (helper V (offset_bound P)) X n t)).
 { eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact CB|exact (source_inclusion G P B HM HC)]|exact MR|exact MC|exact MT|exact MX|exact HN]. }
 pose proof (ArithmeticNormalOffset.normal_offset G q P (helper V (offset_bound P)) X B A n k d t u
  HM MA MX HC CS (ArithmeticDigitBounds.extend_left G V (ArithmeticNormalOffset.limit (offset_bound P))) HK HF N0 HD HU) as NO.
 pose proof (ArithmeticOffsetScope.scope_offset G P B A n k d t u HM MA HC CS HD HK HF HU) as SO.
 pose proof (output_bound G P B A n k d t u HC HF HD HU) as BO.
 pose proof (ArithmeticScopeModelRecovery.recover G (completion_bound P) (completion_table P) W U
  (data_bound (offset_bound P)) (Add n d) u MC MU CW SO BO) as SU.
 exact (ArithmeticRawNormalRecovery.recover G q (helper V (offset_bound P)) (completion_table P)
  (Succ (completion_bound P)) X W U Z Q (data_bound (offset_bound P)) (Add n d) u MX MU MQ CZ NO SU BO).
Defined.
Definition construct G q P B A C R V T W U Z Q n k d t u
 (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (MR:derives G (model C R (Succ C))) (CB:derives G (Le C B))
 (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ C) T (Succ V)))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (data_bound (offset_bound P)) (completion_bound P)))
 (CW:derives G (Le (syntax_bound (offset_bound P)) W))
 (CZ:derives G (Le (normal_bound (offset_bound P)) Z))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HN:derives G (normal q V T n t)) (HD:derives G (Le d B)) (HU:derives G (renamed P k d t u)) :
 derives G (normal q Z Q (Add n d) u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S MA) as PA;rewrite model_rename in PA.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S CB) as PB.
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ S CS) as PS;cbn [rename_formula] in PS;rewrite data_rename in PS.
 pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite syntax_rename in PW.
 pose proof (renaming _ _ S CZ) as PZ;cbn [rename_formula] in PZ;rewrite normal_rename in PZ.
 pose proof (renaming _ _ S HK) as PK.
 pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ S HN) as PN;rewrite ArithmeticNormalOffsetSyntax.normal_rename in PN.
 pose proof (renaming _ _ S HD) as PD.
 pose proof (renaming _ _ S HU) as PO;rewrite renamed_rename in PO.
 pose proof (ArithmeticNormalizedModelExistence.exists_model G (helper V (offset_bound P))
  (completion_table P) (Succ (completion_bound P)) (Succ (helper V (offset_bound P)))) as HExists.
 unfold BEx,shift_term in HExists;cbn [rename_term] in HExists;rewrite ?helper_rename in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite ArithmeticNormalOffsetSyntax.normal_rename;cbn [rename_term].
 eapply (with_model _ q (rename_parameters S P) (shift_term B) (shift_term A) (shift_term C) (shift_term R)
  (shift_term V) (shift_term T) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q) (Var 0));
 [relax PM|relax PA|relax PR|relax PB|relax PT|relax PU|relax PQ|eapply and_right;apply here|
  relax PC|relax PS|relax PW|relax PZ|relax PK|relax PF|relax PN|relax PD|relax PO].
Defined.
Definition universal q : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (conditions (OffsetShiftCoherenceParameters (Var 19) (Var 18) (Var 17) (Var 16) (Var 15))) (Imp (model (Var 14) (Var 13) (Succ (Var 14))) (Imp (model (Var 12) (Var 11) (Succ (Var 12))) (Imp (Le (Var 12) (Var 14)) (Imp (ArithmeticNormalizedFacts.model (Var 10) (Var 11) (Succ (Var 12)) (Var 9) (Succ (Var 10))) (Imp (model (Var 8) (Var 7) (Succ (Var 8))) (Imp (ArithmeticNormalizedFacts.model (Var 6) (Var 7) (Succ (Var 8)) (Var 5) (Succ (Var 6))) (Imp (Le (ArithmeticOffsetShiftEnvelopes.limit (Var 14)) (Var 19)) (Imp (Le (data_bound (Var 19)) (Var 18)) (Imp (Le (syntax_bound (Var 19)) (Var 8)) (Imp (Le (normal_bound (Var 19)) (Var 6)) (Imp (Le (Var 3) (Var 4)) (Imp (fact (Var 13) (Succ (Var 14)) Scope [(Var 4);(Var 1)]) (Imp (normal q (Var 10) (Var 9) (Var 4) (Var 1)) (Imp (Le (Var 2) (Var 14)) (Imp (renamed (OffsetShiftCoherenceParameters (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 3) (Var 2) (Var 1) (Var 0)) (normal q (Var 6) (Var 5) (Add (Var 4) (Var 2)) (Var 0)))))))))))))))))))))))))))))))))))))).
Proof. do 20 apply all_intro;do 16 apply imp_intro;eapply (construct _ q (OffsetShiftCoherenceParameters (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under,under,under,under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition storage V O:=ArithmeticFiniteSetActions.capacity (Succ (helper V O)).
Definition budget V O:=Add (storage V O) (Add (syntax_bound O) (normal_bound O)).
Lemma budget_subst V O f : subst_term f (budget V O)=budget (subst_term f V) (subst_term f O).
Proof. unfold budget,storage,helper,syntax_bound,normal_bound,data_bound,ArithmeticNormalOffset.limit,ArithmeticFiniteSetActions.capacity;
 cbn [subst_term];rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticRawNormalRecoverySyntax.limit_subst;
 rewrite ArithmeticNormalCallBounds.both_subst;
 unfold ArithmeticOffsetScopeOperations.limit;rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition fixed_height:=ArithmeticTermTowerBounds.height (budget (Var 0) (Var 1)).
Definition tower_bound G V O X (HV:derives G (Le V X)) (HO:derives G (Le O X)) :
 derives G (Le (budget V O) (ArithmeticTermTowerBounds.iterate fixed_height X)).
Proof.
 pose (sigma:=fun z=>match z with 0=>V|_=>O end).
 assert (HB:forall z,derives G (Le (sigma z) X)) by (intros [|z];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (budget (Var 0) (Var 1)) G sigma X HB) as H.
 rewrite budget_subst in H;exact H.
Defined.
End ArithmeticNormalOffsetTransfer.
Print Assumptions ArithmeticNormalOffsetTransfer.with_model.
Print Assumptions ArithmeticNormalOffsetTransfer.construct.
Print Assumptions ArithmeticNormalOffsetTransfer.universal.
Print Assumptions ArithmeticNormalOffsetTransfer.tower_bound.
