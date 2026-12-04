(** Original ReadN transport through an arbitrary bounded offset. Source
    normality and the evaluation count are derived, and both helper models
    are eliminated. One fixed setup supplies every destination bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticStandardBounds ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticReadbackCostOutput ArithmeticReadbackCostProgram
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput ArithmeticReadbackStandard
 ArithmeticOffsetNormalBridge ArithmeticOffsetReadbackInput ArithmeticOffsetReadbackBudget ArithmeticNormalCarrier
 ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticWeakOffsetSetup ArithmeticHeadOffsetSetup
 ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticCallSyntax.
Module ArithmeticOffsetReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax
 ArithmeticOffsetReadbackBudget.ArithmeticOffsetReadbackBudget.
Definition preconditions P:=And (ArithmeticOffsetNormalBridge.capacities P)
 (And (Le (ArithmeticStandardBounds.limit (src_bound P)) (old_path_bound P))
 (Le (ArithmeticStandardBounds.limit (src_bound P)) (old_standard_bound P))).
Lemma preconditions_rename P f : rename_formula f (preconditions P)=preconditions (rename_parameters f P).
Proof. unfold preconditions;cbn [rename_formula];rewrite ArithmeticOffsetNormalBridge.capacities_rename,
 !ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Definition cost P:=ArithmeticReadbackCostOutput.limit (src_bound P).
Lemma cost_rename P f : rename_term f (cost P)=cost (rename_parameters f P).
Proof. unfold cost;rewrite ArithmeticReadbackCostOutput.limit_rename;reflexivity. Qed.
Definition standard P K:=ArithmeticReadbackStandardParameters.ReadbackStandardParameters
 (src_bound P) (src_aux P) (src_original P) (Succ (src_bound P))
 (old_path_bound P) (old_path_table P) (old_standard_bound P) (old_standard_table P) (cost P) K.
Definition ready G P K (HM:derives G (conditions P)) (HP:derives G (preconditions P))
 (MK:derives G (ArithmeticReadbackCostProgram.model (cost P) (src_original P) (Succ (src_bound P)) K)) :
 derives G (ArithmeticReadbackStandardSetup.conditions (standard P K)).
Proof.
 unfold ArithmeticReadbackStandardSetup.conditions;apply and_intro;
 [exact (ArithmeticStandardOffsetCarrier.source_auxiliary G P HM)|].
 apply and_intro;[exact (source_path G P HM)|].
 apply and_intro;[exact (source_standard G P HM)|].
 apply and_intro;[exact MK|].
 apply and_intro;[eapply and_left;eapply and_right;exact HP|].
 apply and_intro;[eapply and_right;eapply and_right;exact HP|].
 apply and_intro;[apply reflexive|apply eq_reflexivity].
Defined.
Definition endpoint_scope G P n t d u (HM:derives G (conditions P))
 (HD:derives G (ArithmeticOffsetReadbackInput.data P n t d u)) : derives G (scope P n u).
Proof.
 exact (ArithmeticReadbackScopes.scoped G ArithmeticReadbackScopeSyntax.NormalRead true
  (src_bound P) (src_bound P) (scope_bound P) (src_original P) (src_aux P) (scope_table P) n t d u
  (weak_scope_capacity G P HM) (ArithmeticStandardOffsetCarrier.source_model G P HM)
  (ArithmeticStandardOffsetCarrier.scope_model G P HM) (ArithmeticStandardOffsetCarrier.source_auxiliary G P HM)
  (and_left _ _ _ HD)).
Defined.
Definition with_cost G P K n k e t d u a b W U Z Q
 (HM:derives G (conditions P)) (HP:derives G (preconditions P))
 (MK:derives G (ArithmeticReadbackCostProgram.model (cost P) (src_original P) (Succ (src_bound P)) K))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HD:derives G (ArithmeticOffsetReadbackInput.data P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (uniform P) W)) (CZ:derives G (Le (uniform P) Z)) :
 derives G (result P n e a b Z Q).
Proof.
 pose proof (endpoint_scope G P n t d u HM HD) as HS.
 pose proof (ArithmeticReadbackStandard.construct G true (standard P K) n t d u
  (ready G P K HM HP MK) (and_left _ _ _ HD)) as HCount.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HP) as PP;rewrite preconditions_rename in PP.
 pose proof (renaming _ _ S HK) as PK.
 pose proof (renaming _ _ S HE) as PE.
 pose proof (renaming _ _ S HS) as PS;rewrite scope_rename in PS.
 pose proof (renaming _ _ S HD) as PD;rewrite ArithmeticOffsetReadbackInput.data_rename in PD.
 pose proof (renaming _ _ S HI) as PI;rewrite shifted_rename in PI.
 pose proof (renaming _ _ S HO) as PO;rewrite shifted_rename in PO.
 pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite uniform_rename in PW.
 pose proof (renaming _ _ S CZ) as PZ;cbn [rename_formula] in PZ;rewrite uniform_rename in PZ.
 eapply ex_elim;[exact HCount|].
 unfold shift_formula;rewrite result_rename.
 eapply (ArithmeticOffsetReadbackBudget.construct _ (rename_parameters S P)
  (shift_term n) (shift_term k) (shift_term e) (shift_term t) (Var 0) (shift_term u)
  (shift_term a) (shift_term b) (shift_term W) (shift_term U) (shift_term Z) (shift_term Q));
 [relax PM|eapply and_left;relax PP|relax PK|relax PE|relax PS|
  eapply and_right;eapply and_right;apply here|eapply and_right;relax PD|
  relax PI|relax PO|relax PU|relax PQ|relax PW|relax PZ].
Defined.
Definition construct G P n k e t d u a b W U Z Q
 (HM:derives G (conditions P)) (HP:derives G (preconditions P))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HD:derives G (ArithmeticOffsetReadbackInput.data P n t d u))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (uniform P) W)) (CZ:derives G (Le (uniform P) Z)) :
 derives G (result P n e a b Z Q).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HP) as PP;rewrite preconditions_rename in PP.
 pose proof (renaming _ _ S HK) as PK.
 pose proof (renaming _ _ S HE) as PE.
 pose proof (renaming _ _ S HD) as PD;rewrite ArithmeticOffsetReadbackInput.data_rename in PD.
 pose proof (renaming _ _ S HI) as PI;rewrite shifted_rename in PI.
 pose proof (renaming _ _ S HO) as PO;rewrite shifted_rename in PO.
 pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
 pose proof (renaming _ _ S MQ) as PQ;rewrite ArithmeticNormalizedFacts.model_rename in PQ.
 pose proof (renaming _ _ S CW) as PW;cbn [rename_formula] in PW;rewrite uniform_rename in PW.
 pose proof (renaming _ _ S CZ) as PZ;cbn [rename_formula] in PZ;rewrite uniform_rename in PZ.
 pose proof (ArithmeticReadbackCostProgram.exists_model G (cost P) (src_original P) (Succ (src_bound P))) as HExists.
 unfold BEx,shift_term in HExists;cbn [rename_term] in HExists;rewrite ?cost_rename in HExists.
 eapply ex_elim;[exact HExists|].
 unfold shift_formula;rewrite result_rename.
 eapply (with_cost _ (rename_parameters S P) (Var 0));
 [relax PM|relax PP|eapply and_right;apply here|relax PK|relax PE|relax PD|relax PI|relax PO|relax PU|relax PQ|relax PW|relax PZ].
Defined.
Definition from_readback G P C R T n k e t d u a b W U Z Q
 (HM:derives G (conditions P)) (HP:derives G (preconditions P))
 (MR:derives G (model C R (Succ C)))
 (MT:derives G (ArithmeticNormalizedFacts.model C R (Succ C) T (Succ C)))
 (CS:derives G (Le (ArithmeticNormalCarrier.limit C) (src_bound P)))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HR:derives G (ArithmeticNormalizedFacts.fact T (Succ C) ReadN [n;t;d;u]))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (uniform P) W)) (CZ:derives G (Le (uniform P) Z)) :
 derives G (result P n e a b Z Q).
Proof. exact (construct G P n k e t d u a b W U Z Q HM HP HK HE
 (ArithmeticOffsetReadbackInput.construct G P C R T n t d u HM MR MT CS HR) HI HO MU MQ CW CZ). Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (conditions (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15))) (Imp (preconditions (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15))) (Imp (model (Var 14) (Var 13) (Succ (Var 14))) (Imp (ArithmeticNormalizedFacts.model (Var 14) (Var 13) (Succ (Var 14)) (Var 12) (Succ (Var 14))) (Imp (Le (ArithmeticNormalCarrier.limit (Var 14)) (src_bound (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)))) (Imp (Le (Var 10) (Var 11)) (Imp (Le (Var 9) (src_bound (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)))) (Imp (ArithmeticNormalizedFacts.fact (Var 12) (Succ (Var 14)) ReadN [(Var 11);(Var 8);(Var 7);(Var 6)]) (Imp (shifted (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 10) (Var 9) (Var 8) (Var 5)) (Imp (shifted (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 10) (Var 9) (Var 6) (Var 4)) (Imp (model (Var 3) (Var 2) (Succ (Var 3))) (Imp (ArithmeticNormalizedFacts.model (Var 1) (Var 2) (Succ (Var 3)) (Var 0) (Succ (Var 1))) (Imp (Le (uniform (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15))) (Var 3)) (Imp (Le (uniform (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15))) (Var 1)) (result (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 11) (Var 9) (Var 5) (Var 4) (Var 1) (Var 0))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))).
Proof. do 51 apply all_intro;do 14 apply imp_intro;eapply (from_readback _ (StandardOffsetParameters (ArithmeticHeadOffsetSetup.HeadOffsetParameters (ArithmeticWeakOffsetSetup.WeakOffsetParameters (ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 50) (Var 49) (Var 48) (Var 47) (Var 46)) (Var 45) (Var 44) (Var 43) (Var 42) (Var 41) (Var 40) (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29)) (Var 28) (Var 27) (Var 26)) (Var 25) (Var 24) (Var 23)) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15)) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under,under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here]. Defined.
Definition helper_storage C B:=Add
 (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticNormalCarrier.limit C)))
 (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticReadbackCostOutput.limit B))).
Lemma helper_storage_subst C B f : subst_term f (helper_storage C B)=helper_storage (subst_term f C) (subst_term f B).
Proof. unfold helper_storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];
 rewrite ArithmeticNormalCarrier.limit_subst,ArithmeticReadbackCostOutput.limit_subst;reflexivity. Qed.
Definition helper_height:=ArithmeticTermTowerBounds.height (helper_storage (Var 0) (Var 1)).
Definition helper_budget G C B X (HC:derives G (Le C X)) (HB:derives G (Le B X)) :
 derives G (Le (helper_storage C B) (ArithmeticTermTowerBounds.iterate helper_height X)).
Proof.
 pose (sigma:=fun z=>match z with 0=>C|_=>B end).
 assert (H:forall z,derives G (Le (sigma z) X)) by (intros [|z];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (helper_storage (Var 0) (Var 1)) G sigma X H) as D.
 rewrite helper_storage_subst in D;exact D.
Defined.
End ArithmeticOffsetReadback.
Print Assumptions ArithmeticOffsetReadback.with_cost.
Print Assumptions ArithmeticOffsetReadback.construct.
Print Assumptions ArithmeticOffsetReadback.from_readback.
Print Assumptions ArithmeticOffsetReadback.universal.
Print Assumptions ArithmeticOffsetReadback.helper_budget.
