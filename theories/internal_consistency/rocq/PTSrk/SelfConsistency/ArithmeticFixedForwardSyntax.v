(** Fixed helper models and bounded raw/code/work state for forward iteration. *)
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
Module ArithmeticFixedForwardSyntax.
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
Import ArithmeticFixedForwardBudget.ArithmeticFixedForwardBudget.
(** f: b,I,J,R,N,H,S,U,V,K,X,Q,D,n,c. *)
Definition conditions (f:nat->term):=And
 (ArithmeticFixedForwardModels.models (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12))
 (And (Le (f 13) (f 0)) (Le (f 14) (f 0))).
Definition domain (f:nat->term):=fields (f 0) (f 1) (f 2).
Definition entry (f:nat->term) p t:=And
 (ArithmeticNormalNodeEnvelope.entry (counts (f 0) (f 1) (f 2)) (f 12) (f 0) p t)
 (ArithmeticUniformNormalCodeStep.entry (original (f 0) (f 1) (f 2)) (f 7) (context (f 0) (f 1)) (nodes (f 0) (f 1)) (seed (f 0)) p (f 13) t).
Definition state (f:nat->term) i t u p j:=And (entry f p t) (And (entry f p u)
 (And (Le (Add p i) (f 1)) (And (Le j (ArithmeticAffineIterationEnvelope.value (raw (f 0) (f 1)) (f 2) p))
 (ArithmeticForwardState.state (common (f 0) (f 1) (f 2)) (f 3) (f 4) (f 5) (f 6) (f 13) t i (f 14) j u)))).
Definition result (f:nat->term) i u:=ArithmeticNormalHistorySyntax.result (step (f 0) (f 1) (f 2)) (f 11) (f 13) u (f 14) i.
Definition point f i t u p j:=Imp (state f i t u p j) (result f i u).
Definition at_code f i:=alls 4 (domain f)
 (point (fun z=>up 4 (f z)) (up 4 i) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property f:=at_code (fun z=>shift_term (f z)) (Var 0).
Lemma conditions_rename f  rho : rename_formula rho (conditions f)=conditions (fun z=>rename_term rho (f z)).
Proof. unfold conditions;cbn [rename_formula rename_term];rewrite !ArithmeticFixedForwardModels.models_rename;reflexivity. Qed.
Lemma conditions_subst f  sigma : subst_formula sigma (conditions f)=conditions (fun z=>subst_term sigma (f z)).
Proof. unfold conditions;cbn [subst_formula subst_term];rewrite !ArithmeticFixedForwardModels.models_subst;reflexivity. Qed.
Lemma domain_rename f  rho : rename_term rho (domain f)=domain (fun z=>rename_term rho (f z)).
Proof. unfold domain;cbn [rename_formula rename_term];rewrite !fields_rename;reflexivity. Qed.
Lemma domain_subst f  sigma : subst_term sigma (domain f)=domain (fun z=>subst_term sigma (f z)).
Proof. unfold domain;cbn [subst_formula subst_term];rewrite !fields_subst;reflexivity. Qed.
Lemma entry_rename f p t rho : rename_formula rho (entry f p t)=entry (fun z=>rename_term rho (f z)) (rename_term rho p) (rename_term rho t).
Proof. unfold entry;cbn [rename_formula rename_term];rewrite !ArithmeticNormalNodeEnvelope.entry_rename,!ArithmeticUniformNormalCodeStep.entry_rename,!counts_rename,!original_rename,!context_rename,!nodes_rename,!seed_rename;reflexivity. Qed.
Lemma entry_subst f p t sigma : subst_formula sigma (entry f p t)=entry (fun z=>subst_term sigma (f z)) (subst_term sigma p) (subst_term sigma t).
Proof. unfold entry;cbn [subst_formula subst_term];rewrite !ArithmeticNormalNodeEnvelope.entry_subst,!ArithmeticUniformNormalCodeStep.entry_subst,!counts_subst,!original_subst,!context_subst,!nodes_subst,!seed_subst;reflexivity. Qed.
Lemma state_rename f i t u p j rho : rename_formula rho (state f i t u p j)=state (fun z=>rename_term rho (f z)) (rename_term rho i) (rename_term rho t) (rename_term rho u) (rename_term rho p) (rename_term rho j).
Proof. unfold state;cbn [rename_formula rename_term];rewrite !entry_rename,!ArithmeticAffineIterationEnvelope.value_rename,!raw_rename,!ArithmeticForwardState.state_rename,!common_rename;reflexivity. Qed.
Lemma state_subst f i t u p j sigma : subst_formula sigma (state f i t u p j)=state (fun z=>subst_term sigma (f z)) (subst_term sigma i) (subst_term sigma t) (subst_term sigma u) (subst_term sigma p) (subst_term sigma j).
Proof. unfold state;cbn [subst_formula subst_term];rewrite !entry_subst,!ArithmeticAffineIterationEnvelope.value_subst,!raw_subst,!ArithmeticForwardState.state_subst,!common_subst;reflexivity. Qed.
Lemma result_rename f i u rho : rename_formula rho (result f i u)=result (fun z=>rename_term rho (f z)) (rename_term rho i) (rename_term rho u).
Proof. unfold result;cbn [rename_formula rename_term];rewrite !ArithmeticNormalHistorySyntax.result_rename,!step_rename;reflexivity. Qed.
Lemma result_subst f i u sigma : subst_formula sigma (result f i u)=result (fun z=>subst_term sigma (f z)) (subst_term sigma i) (subst_term sigma u).
Proof. unfold result;cbn [subst_formula subst_term];rewrite !ArithmeticNormalHistorySyntax.result_subst,!step_subst;reflexivity. Qed.
Lemma point_rename f i t u p j rho : rename_formula rho (point f i t u p j)=point (fun z=>rename_term rho (f z)) (rename_term rho i) (rename_term rho t) (rename_term rho u) (rename_term rho p) (rename_term rho j).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !state_rename,!result_rename;reflexivity. Qed.
Lemma point_subst f i t u p j sigma : subst_formula sigma (point f i t u p j)=point (fun z=>subst_term sigma (f z)) (subst_term sigma i) (subst_term sigma t) (subst_term sigma u) (subst_term sigma p) (subst_term sigma j).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !state_subst,!result_subst;reflexivity. Qed.
Lemma conditions_bounded f : bounded (conditions f).
Proof. apply bounded_and;[apply ArithmeticFixedForwardModels.models_bounded|repeat constructor]. Qed.
Lemma entry_bounded f p t : bounded (entry f p t).
Proof. apply bounded_and;[apply ArithmeticNormalNodeEnvelope.entry_bounded|apply ArithmeticUniformNormalCodeStep.entry_bounded]. Qed.
Lemma state_bounded f i t u p j : bounded (state f i t u p j).
Proof. do 2 (apply bounded_and;[apply entry_bounded|]);do 2 (apply bounded_and;[constructor|]);apply ArithmeticForwardState.state_bounded. Qed.
Lemma result_bounded f i u : bounded (result f i u).
Proof. apply ArithmeticNormalHistorySyntax.result_bounded. Qed.
Lemma point_bounded f i t u p j : bounded (point f i t u p j).
Proof. apply bounded_imp;[apply state_bounded|apply result_bounded]. Qed.
Lemma at_bounded f i : bounded (at_code f i).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma point_congr f g i t u p j (E:forall z,f z=g z) : point f i t u p j=point g i t u p j.
Proof. unfold point,state,entry,result;repeat rewrite E;reflexivity. Qed.
Lemma at_congr f g i (E:forall z,f z=g z) : at_code f i=at_code g i.
Proof. unfold at_code,domain;repeat rewrite E;f_equal;apply point_congr;intro z;rewrite E;reflexivity. Qed.
Lemma at_rename f i rho : rename_formula rho (at_code f i)=at_code (fun z=>rename_term rho (f z)) (rename_term rho i).
Proof. unfold at_code;rewrite all_block_rename,point_rename,domain_rename,!up_rename.
 f_equal;apply point_congr;intro z;apply up_rename. Qed.
Lemma at_subst f i sigma : subst_formula sigma (at_code f i)=at_code (fun z=>subst_term sigma (f z)) (subst_term sigma i).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,domain_subst,!lifted_up.
 f_equal;apply point_congr;intro z;apply lifted_up. Qed.
Lemma property_inst f i : inst i (property f)=at_code f i.
Proof. unfold property,inst;rewrite at_subst;cbn [subst_term replace_zero].
 apply at_congr;intro z;apply instantiate_shift_term. Qed.
Lemma property_rename f rho : rename_formula (lift_rename rho) (property f)=property (fun z=>rename_term rho (f z)).
Proof. unfold property;rewrite at_rename;cbn [rename_term lift_rename].
 apply at_congr;intro z;apply rename_shift. Qed.
Lemma past_property f : past (property f)=before (property (fun z=>shift_term (f z))) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition values t u p j z : term:=match z with 0=>j|1=>p|2=>u|_=>t end.
Definition use_at G f i t u p j (HA:derives G (at_code f i))
 (HB:forall z,z<4->derives G (Le (values t u p j z) (domain f)))
 (HS:derives G (state f i t u p j)) : derives G (result f i u).
Proof. pose proof (assigned 4 G (domain f) _ (values t u p j) HB HA) as HX;
 rewrite point_subst,!assign_up in HX.
 rewrite (point_congr _ f _ _ _ _ _ (fun z=>assign_up 4 (values t u p j) (f z))) in HX.
 exact (imp_elim _ _ _ HX HS). Defined.
Definition prior G f i a t u p j (HP:derives G (before (property f) i))
 (HV:derives G (Le (Succ a) i))
 (HB:forall z,z<4->derives G (Le (values t u p j z) (domain f)))
 (HS:derives G (state f a t u p j)) : derives G (result f a u).
Proof. pose proof (use_row G _ i a HP HV) as HA;rewrite property_inst in HA;exact (use_at G f a t u p j HA HB HS). Defined.
End ArithmeticFixedForwardSyntax.
Print Assumptions ArithmeticFixedForwardSyntax.use_at.
