(** One bounded target-code induction carries original Scope/code bounds and fixed-model Standard recovery. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticStandardRecoverySyntax.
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
Definition context (f:nat->term):=Add (f 12) (f 13).
Definition clock (f:nat->term) q j a:=Add q (ArithmeticStandardBranchPotential.potential (f 13) j a).
Definition raw (f:nat->term):=Add (context f) (Add (f 16)
 (Exp (ArithmeticUniformNormalCodeStep.value (context f) (f 13) (f 15) (f 17)))).
Definition destination_bound f:=ArithmeticTermTowerBounds.iterate ArithmeticHeadRecoveryCapacity.fixed_height (raw f).
Definition domain (f:nat->term):=Add (f 10) (Add (f 8) (Add (f 16) (f 17))).
Lemma context_rename f rho : rename_term rho (context f)=context (fun z=>rename_term rho (f z)).
Proof. reflexivity. Qed.
Lemma context_subst f sigma : subst_term sigma (context f)=context (fun z=>subst_term sigma (f z)).
Proof. reflexivity. Qed.
Lemma raw_rename f rho : rename_term rho (raw f)=raw (fun z=>rename_term rho (f z)).
Proof. reflexivity. Qed.
Lemma raw_subst f sigma : subst_term sigma (raw f)=raw (fun z=>subst_term sigma (f z)).
Proof. reflexivity. Qed.
Lemma destination_bound_rename f rho : rename_term rho (destination_bound f)=destination_bound (fun z=>rename_term rho (f z)).
Proof. unfold destination_bound;rewrite ArithmeticTermTowerBounds.iterate_rename,raw_rename;reflexivity. Qed.
Lemma destination_bound_subst f sigma : subst_term sigma (destination_bound f)=destination_bound (fun z=>subst_term sigma (f z)).
Proof. unfold destination_bound;rewrite ArithmeticTermTowerBounds.iterate_subst,raw_subst;reflexivity. Qed.
Lemma domain_rename f rho : rename_term rho (domain f)=domain (fun z=>rename_term rho (f z)).
Proof. reflexivity. Qed.
Lemma domain_subst f sigma : subst_term sigma (domain f)=domain (fun z=>subst_term sigma (f z)).
Proof. reflexivity. Qed.
Lemma clock_rename f q j a rho : rename_term rho (clock f q j a)=clock (fun z=>rename_term rho (f z)) (rename_term rho q) (rename_term rho j) (rename_term rho a).
Proof. reflexivity. Qed.
Lemma clock_subst f q j a sigma : subst_term sigma (clock f q j a)=clock (fun z=>subst_term sigma (f z)) (subst_term sigma q) (subst_term sigma j) (subst_term sigma a).
Proof. reflexivity. Qed.
Definition state (f:nat->term) n t j a p q:=And
 (ArithmeticTermNodesProgram.fact (f 8) (f 9) t a)
 (And (Le a (ArithmeticQuadraticEnvelope.value (f 14) p))
 (And (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) q n t)
 (And (Le (Add p j) (f 16)) (And (Le (clock f q j a) (f 17))
 (Le (Add n (ArithmeticStandardBranchPotential.potential (f 13) j a)) (f 12)))))).
Definition output (f:nat->term) u n t j a q:=And
 (ArithmeticUniformNormalCodeStep.entry (f 0) (f 1) (context f) (f 13) (f 15) (clock f q j a) n u)
 (ArithmeticStandardProgram.fact (f 22) (f 23) n t j u).
Definition point (f:nat->term) u n t j a p q:=Imp
 (ArithmeticStandardProgram.fact (f 10) (f 11) n t j u) (Imp (state f n t j a p q) (output f u n t j a q)).
Definition at_code (f:nat->term) u:=alls 6 (domain f)
 (point (fun z=>up 6 (f z)) (up 6 u) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property f:=at_code (fun z=>shift_term (f z)) (Var 0).
Lemma state_bounded f n t j a p q : bounded (state f n t j a p q).
Proof. apply bounded_and;[apply ArithmeticTermNodesProgram.fact_bounded|].
 apply bounded_and;[constructor|apply bounded_and;[apply ArithmeticUniformNormalCodeStep.entry_bounded|repeat constructor]]. Qed.
Lemma output_bounded f u n t j a q : bounded (output f u n t j a q).
Proof. apply bounded_and;[apply ArithmeticUniformNormalCodeStep.entry_bounded|apply ArithmeticStandardProgram.fact_bounded]. Qed.
Lemma point_bounded f u n t j a p q : bounded (point f u n t j a p q).
Proof. apply bounded_imp;[apply ArithmeticStandardProgram.fact_bounded|apply bounded_imp;[apply state_bounded|apply output_bounded]]. Qed.
Lemma at_bounded f u : bounded (at_code f u).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma state_rename f n t j a p q rho : rename_formula rho (state f n t j a p q)=state (fun z=>rename_term rho (f z)) (rename_term rho n) (rename_term rho t) (rename_term rho j) (rename_term rho a) (rename_term rho p) (rename_term rho q).
Proof. unfold state;cbn [rename_formula rename_term];rewrite ArithmeticTermNodesProgram.fact_rename,ArithmeticQuadraticEnvelope.value_rename,ArithmeticUniformNormalCodeStep.entry_rename,context_rename,clock_rename,ArithmeticStandardBranchPotential.potential_rename;reflexivity. Qed.
Lemma state_subst f n t j a p q sigma : subst_formula sigma (state f n t j a p q)=state (fun z=>subst_term sigma (f z)) (subst_term sigma n) (subst_term sigma t) (subst_term sigma j) (subst_term sigma a) (subst_term sigma p) (subst_term sigma q).
Proof. unfold state;cbn [subst_formula subst_term];rewrite ArithmeticTermNodesProgram.fact_subst,ArithmeticQuadraticEnvelope.value_subst,ArithmeticUniformNormalCodeStep.entry_subst,context_subst,clock_subst,ArithmeticStandardBranchPotential.potential_subst;reflexivity. Qed.
Lemma output_rename f u n t j a q rho : rename_formula rho (output f u n t j a q)=output (fun z=>rename_term rho (f z)) (rename_term rho u) (rename_term rho n) (rename_term rho t) (rename_term rho j) (rename_term rho a) (rename_term rho q).
Proof. unfold output;cbn [rename_formula];rewrite ArithmeticUniformNormalCodeStep.entry_rename,ArithmeticStandardProgram.fact_rename,context_rename,clock_rename;reflexivity. Qed.
Lemma output_subst f u n t j a q sigma : subst_formula sigma (output f u n t j a q)=output (fun z=>subst_term sigma (f z)) (subst_term sigma u) (subst_term sigma n) (subst_term sigma t) (subst_term sigma j) (subst_term sigma a) (subst_term sigma q).
Proof. unfold output;cbn [subst_formula];rewrite ArithmeticUniformNormalCodeStep.entry_subst,ArithmeticStandardProgram.fact_subst,context_subst,clock_subst;reflexivity. Qed.
Lemma point_rename f u n t j a p q rho : rename_formula rho (point f u n t j a p q)=point (fun z=>rename_term rho (f z)) (rename_term rho u) (rename_term rho n) (rename_term rho t) (rename_term rho j) (rename_term rho a) (rename_term rho p) (rename_term rho q).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticStandardProgram.fact_rename,state_rename,output_rename;reflexivity. Qed.
Lemma point_subst f u n t j a p q sigma : subst_formula sigma (point f u n t j a p q)=point (fun z=>subst_term sigma (f z)) (subst_term sigma u) (subst_term sigma n) (subst_term sigma t) (subst_term sigma j) (subst_term sigma a) (subst_term sigma p) (subst_term sigma q).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticStandardProgram.fact_subst,state_subst,output_subst;reflexivity. Qed.
Lemma point_congr f g u n t j a p q (E:forall z,f z=g z) : point f u n t j a p q=point g u n t j a p q.
Proof. unfold point,state,output,clock,context;repeat rewrite E;reflexivity. Qed.
Lemma at_congr f g u (E:forall z,f z=g z) : at_code f u=at_code g u.
Proof. unfold at_code,domain;repeat rewrite E;f_equal;apply point_congr;intro z;rewrite E;reflexivity. Qed.
Lemma at_rename f u rho : rename_formula rho (at_code f u)=at_code (fun z=>rename_term rho (f z)) (rename_term rho u).
Proof. unfold at_code;rewrite all_block_rename,point_rename,domain_rename,!up_rename.
 f_equal;apply point_congr;intro z;apply up_rename. Qed.
Lemma at_subst f u sigma : subst_formula sigma (at_code f u)=at_code (fun z=>subst_term sigma (f z)) (subst_term sigma u).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,domain_subst,!lifted_up.
 f_equal;apply point_congr;intro z;apply lifted_up. Qed.
Lemma property_inst f u : inst u (property f)=at_code f u.
Proof. unfold property,inst;rewrite at_subst;cbn [subst_term replace_zero].
 apply at_congr;intro z;apply instantiate_shift_term. Qed.
Lemma property_rename f rho : rename_formula (lift_rename rho) (property f)=property (fun z=>rename_term rho (f z)).
Proof. unfold property;rewrite at_rename;cbn [rename_term lift_rename].
 apply at_congr;intro z;apply rename_shift. Qed.
Lemma past_property f : past (property f)=before (property (fun z=>shift_term (f z))) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G f u n t j a p q (HA:derives G (at_code f u))
 (HF:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n t j u))
 (HS:derives G (state f n t j a p q)) : derives G (output f u n t j a q).
Proof.
 pose (v:=fun z=>match z with 0=>q|1=>p|2=>a|3=>j|4=>t|_=>n end).
 assert (BP:derives G (Le p (f 16))) by (eapply transitive;[apply extend_right|eapply and_left;do 3 eapply and_right;exact HS]).
 assert (BQ:derives G (Le q (f 17))) by (eapply transitive;[apply extend_right|eapply and_left;do 4 eapply and_right;exact HS]).
 pose proof (and_left _ _ _ HS) as NODE.
 assert (HB:forall z,z<6->derives G (Le (v z) (domain f))).
 { intros [|[|[|[|[|[|z]]]]]] Hz;try lia;unfold v,domain.
 - eapply transitive;[exact BQ|eapply transitive;[apply extend_left|eapply transitive;apply extend_left]].
 - eapply transitive;[exact BP|eapply transitive;[apply extend_right|eapply transitive;apply extend_left]].
 - eapply transitive;[apply reflects;exact (field_bound G (f 9) (Succ (f 8)) Context [t;a] 1 NODE)|eapply transitive;[apply extend_right|apply extend_left]].
 - eapply transitive;[apply reflects;exact (field_bound G (f 11) (Succ (f 10)) Context [n;t;j;u] 2 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (f 11) (Succ (f 10)) Context [n;t;j;u] 1 HF)|apply extend_right].
 - eapply transitive;[apply reflects;exact (field_bound G (f 11) (Succ (f 10)) Context [n;t;j;u] 0 HF)|apply extend_right]. }
 pose proof (assigned 6 G (domain f) _ v HB HA) as HX;rewrite point_subst,!assign_up in HX.
 rewrite (point_congr _ f _ _ _ _ _ _ _ (fun z=>assign_up 6 v (f z))) in HX.
 exact (imp_elim _ _ _ (imp_elim _ _ _ HX HF) HS).
Defined.
Definition prior G f u v n t j a p q (HP:derives G (before (property f) u))
 (HV:derives G (Le (Succ v) u))
 (HF:derives G (ArithmeticStandardProgram.fact (f 10) (f 11) n t j v))
 (HS:derives G (state f n t j a p q)) : derives G (output f v n t j a q).
Proof. pose proof (use_row G _ u v HP HV) as HA;rewrite property_inst in HA;exact (use_at G f v n t j a p q HA HF HS). Defined.
End ArithmeticStandardRecoverySyntax.
Print Assumptions ArithmeticStandardRecoverySyntax.use_at.
