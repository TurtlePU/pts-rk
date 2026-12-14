(** Bounded fixed-carrier history state and its course-of-values property. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticStandardBounds ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryBudget ArithmeticNormalizedFacts ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticStandardBoundedPrefix ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticRawSubstitutionModelSyntax.
Module ArithmeticFixedHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

Import ArithmeticFixedHistoryBudget.ArithmeticFixedHistoryBudget ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition models (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticNormalStepProgram.model (f 4) (f 3) (Succ (f 2)) (f 5))
 (And (ArithmeticStandardChainSyntax.common (carrier f) (f 7) (f 8) (f 9) (f 10))
 (ArithmeticNormalStepProgram.model (carrier f) (f 8) (Succ (carrier f)) (f 11))))).
Definition conditions (f:nat->term):=And (models f)
 (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])
 (digitF (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) Zero (f 14))).
Definition output (f:nat->term) p v:=And (fact (f 7) (Succ (carrier f)) Scope [f 12;v])
 (ArithmeticStandardBoundedPrefix.result (carrier f) (f 10) (f 12) (f 13) v (work f p)).
Definition result (f:nat->term):=output f (f 6) (f 14).
Definition state (f:nat->term) i p j u:=And (fact (f 7) (Succ (carrier f)) Scope [f 12;u])
 (And (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) j u)
 (And (digitF (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) i u)
 (And (ArithmeticNormalHistorySyntax.rows (f 4) (f 5) (f 12) (f 15) i)
 (And (Le (Add p i) (f 6)) (Le j (work f p)))))).
Definition point f i p j u:=Imp (state f i p j u) (result f).
Definition at_code f i:=alls 3 (domain f) (point (fun z=>up 3 (f z)) (up 3 i) (Var 2) (Var 1) (Var 0)).
Definition property f:=at_code (fun z=>shift_term (f z)) (Var 0).
Lemma models_rename f rho : rename_formula rho (models f)=models (fun z=>rename_term rho (f z)).
Proof.
 unfold models.
 cbn [rename_formula].
 rewrite (model_rename (f 0) (f 1) (Succ (f 0)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)) rho).
 rewrite (ArithmeticNormalStepProgram.model_rename (f 4) (f 3) (Succ (f 2)) (f 5) rho).
 rewrite (ArithmeticStandardChainSyntax.common_rename (carrier f) (f 7) (f 8) (f 9) (f 10) rho).
 rewrite (ArithmeticNormalStepProgram.model_rename (carrier f) (f 8) (Succ (carrier f)) (f 11) rho).
 cbn [rename_term].
 rewrite !carrier_rename.
 reflexivity. Qed.
Lemma models_subst f sigma : subst_formula sigma (models f)=models (fun z=>subst_term sigma (f z)).
Proof.
 unfold models.
 cbn [subst_formula].
 rewrite (ArithmeticHornModelSubstitution.original_model_subst (f 0) (f 1) (Succ (f 0)) sigma).
 rewrite (ArithmeticNeutralTraceSetup.normalized_subst (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)) sigma).
 rewrite (ArithmeticNormalStepProgram.model_subst (f 4) (f 3) (Succ (f 2)) (f 5) sigma).
 rewrite (ArithmeticStandardChainSyntax.common_subst (carrier f) (f 7) (f 8) (f 9) (f 10) sigma).
 rewrite (ArithmeticNormalStepProgram.model_subst (carrier f) (f 8) (Succ (carrier f)) (f 11) sigma).
 cbn [subst_term].
 rewrite !carrier_subst.
 reflexivity. Qed.
Lemma conditions_rename f rho : rename_formula rho (conditions f)=conditions (fun z=>rename_term rho (f z)).
Proof. unfold conditions;cbn [rename_formula rename_term];rewrite !models_rename,!fact_rename,!bounded_digit_rename,!ArithmeticNormalHistorySyntax.width_rename;reflexivity. Qed.
Lemma conditions_subst f sigma : subst_formula sigma (conditions f)=conditions (fun z=>subst_term sigma (f z)).
Proof. unfold conditions;cbn [subst_formula subst_term];rewrite !models_subst,!fact_subst,!bounded_digit_subst,!ArithmeticNormalHistorySyntax.width_subst;reflexivity. Qed.
Lemma output_rename f p v rho : rename_formula rho (output f p v)=output (fun z=>rename_term rho (f z)) (rename_term rho p) (rename_term rho v).
Proof.
 unfold output.
 cbn [rename_formula].
 rewrite (fact_rename (f 7) (Succ (carrier f)) Scope [f 12;v] rho).
 rewrite (ArithmeticStandardBoundedPrefix.result_rename (carrier f) (f 10) (f 12) (f 13) v (work f p) rho).
 cbn [rename_term map].
 rewrite !carrier_rename,!work_rename.
 reflexivity. Qed.
Lemma output_subst f p v sigma : subst_formula sigma (output f p v)=output (fun z=>subst_term sigma (f z)) (subst_term sigma p) (subst_term sigma v).
Proof.
 unfold output.
 cbn [subst_formula].
 rewrite (fact_subst (f 7) (Succ (carrier f)) Scope [f 12;v] sigma).
 rewrite (ArithmeticStandardBoundedPrefix.result_subst (carrier f) (f 10) (f 12) (f 13) v (work f p) sigma).
 cbn [subst_term map].
 rewrite !carrier_subst,!work_subst.
 reflexivity. Qed.
Lemma result_rename f rho : rename_formula rho (result f)=result (fun z=>rename_term rho (f z)).
Proof. unfold result;cbn [rename_formula rename_term];rewrite !output_rename;reflexivity. Qed.
Lemma result_subst f sigma : subst_formula sigma (result f)=result (fun z=>subst_term sigma (f z)).
Proof. unfold result;cbn [subst_formula subst_term];rewrite !output_subst;reflexivity. Qed.
Lemma state_rename f i p j u rho : rename_formula rho (state f i p j u)=state (fun z=>rename_term rho (f z)) (rename_term rho i) (rename_term rho p) (rename_term rho j) (rename_term rho u).
Proof.
 unfold state.
 cbn [rename_formula].
 rewrite (fact_rename (f 7) (Succ (carrier f)) Scope [f 12;u] rho).
 rewrite (ArithmeticStandardProgram.fact_rename (carrier f) (f 10) (f 12) (f 13) j u rho).
 rewrite (bounded_digit_rename (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) i u rho).
 rewrite (ArithmeticNormalHistorySyntax.rows_rename (f 4) (f 5) (f 12) (f 15) i rho).
 cbn [rename_term map].
 rewrite !carrier_rename,!work_rename,!ArithmeticNormalHistorySyntax.width_rename.
 reflexivity. Qed.
Lemma state_subst f i p j u sigma : subst_formula sigma (state f i p j u)=state (fun z=>subst_term sigma (f z)) (subst_term sigma i) (subst_term sigma p) (subst_term sigma j) (subst_term sigma u).
Proof.
 unfold state.
 cbn [subst_formula].
 rewrite (fact_subst (f 7) (Succ (carrier f)) Scope [f 12;u] sigma).
 rewrite (ArithmeticStandardProgram.fact_subst (carrier f) (f 10) (f 12) (f 13) j u sigma).
 rewrite (bounded_digit_subst (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) i u sigma).
 rewrite (ArithmeticNormalHistorySyntax.rows_subst (f 4) (f 5) (f 12) (f 15) i sigma).
 cbn [subst_term map].
 rewrite !carrier_subst,!work_subst,!ArithmeticNormalHistorySyntax.width_subst.
 reflexivity. Qed.
Lemma point_rename f i p j u rho : rename_formula rho (point f i p j u)=point (fun z=>rename_term rho (f z)) (rename_term rho i) (rename_term rho p) (rename_term rho j) (rename_term rho u).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !state_rename,!result_rename;reflexivity. Qed.
Lemma point_subst f i p j u sigma : subst_formula sigma (point f i p j u)=point (fun z=>subst_term sigma (f z)) (subst_term sigma i) (subst_term sigma p) (subst_term sigma j) (subst_term sigma u).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !state_subst,!result_subst;reflexivity. Qed.
Lemma models_bounded f : bounded (models f).
Proof. apply bounded_and;[apply ArithmeticRawSubstitutionModelSyntax.original_bounded|].
 apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|].
 apply bounded_and;[apply ArithmeticNormalStepProgram.model_bounded|].
 apply bounded_and;[apply ArithmeticStandardChainSyntax.common_bounded|apply ArithmeticNormalStepProgram.model_bounded]. Qed.
Lemma conditions_bounded f : bounded (conditions f).
Proof. apply bounded_and;[apply models_bounded|apply bounded_and;[apply fact_bounded|apply digit_bounded]]. Qed.
Lemma output_bounded f p v : bounded (output f p v).
Proof. apply bounded_and;[apply fact_bounded|apply ArithmeticStandardBoundedPrefix.result_bounded]. Qed.
Lemma result_bounded f : bounded (result f).
Proof. apply output_bounded. Qed.
Lemma state_bounded f i p j u : bounded (state f i p j u).
Proof. apply bounded_and;[apply fact_bounded|].
 apply bounded_and;[apply ArithmeticStandardProgram.fact_bounded|].
 apply bounded_and;[apply digit_bounded|].
 apply bounded_and;[apply ArithmeticNormalHistorySyntax.rows_bounded|repeat constructor]. Qed.
Lemma point_bounded f i p j u : bounded (point f i p j u).
Proof. apply bounded_imp;[apply state_bounded|apply result_bounded]. Qed.
Lemma at_bounded f i : bounded (at_code f i).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_congr f g i p j u (E:forall z,f z=g z) : point f i p j u=point g i p j u.
Proof. unfold point,state,result,output,carrier,fields,work,raw;repeat rewrite E;reflexivity. Qed.
Lemma at_congr f g i (E:forall z,f z=g z) : at_code f i=at_code g i.
Proof. unfold at_code,domain,carrier,fields,work,raw;repeat rewrite E;f_equal;apply point_congr;intro z;rewrite E;reflexivity. Qed.
Lemma at_rename f i rho : rename_formula rho (at_code f i)=at_code (fun z=>rename_term rho (f z)) (rename_term rho i).
Proof. unfold at_code;rewrite all_block_rename,point_rename,domain_rename,!up_rename.
 f_equal;apply point_congr;intro z;apply up_rename. Qed.
Lemma at_subst f i sigma : subst_formula sigma (at_code f i)=at_code (fun z=>subst_term sigma (f z)) (subst_term sigma i).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,domain_subst,!lifted_up.
 f_equal;apply point_congr;intro z;apply lifted_up. Qed.
Lemma property_inst f i : inst i (property f)=at_code f i.
Proof. unfold property,inst;rewrite at_subst;cbn [subst_term replace_zero];apply at_congr;intro z;apply instantiate_shift_term. Qed.
Lemma property_rename f rho : rename_formula (lift_rename rho) (property f)=property (fun z=>rename_term rho (f z)).
Proof. unfold property;rewrite at_rename;cbn [rename_term lift_rename];apply at_congr;intro z;apply rename_shift. Qed.
Lemma past_property f : past (property f)=before (property (fun z=>shift_term (f z))) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition values p j u z : term:=match z with 0=>u|1=>j|_=>p end.
Definition use_at G f i p j u (HA:derives G (at_code f i))
 (HB:forall z,z<3->derives G (Le (values p j u z) (domain f)))
 (HS:derives G (state f i p j u)) : derives G (result f).
Proof. pose proof (assigned 3 G (domain f) _ (values p j u) HB HA) as HX;rewrite point_subst,!assign_up in HX.
 rewrite (point_congr _ f _ _ _ _ (fun z=>assign_up 3 (values p j u) (f z))) in HX;exact (imp_elim _ _ _ HX HS). Defined.
Definition prior G f i a p j u (HP:derives G (before (property f) i))
 (HV:derives G (Le (Succ a) i))
 (HB:forall z,z<3->derives G (Le (values p j u z) (domain f)))
 (HS:derives G (state f a p j u)) : derives G (result f).
Proof. pose proof (use_row G _ i a HP HV) as HA;rewrite property_inst in HA;exact (use_at G f a p j u HA HB HS). Defined.
End ArithmeticFixedHistorySyntax.
Print Assumptions ArithmeticFixedHistorySyntax.use_at.
