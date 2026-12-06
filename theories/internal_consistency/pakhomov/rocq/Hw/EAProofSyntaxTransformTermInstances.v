(** Literal raw-term identity, global lifting, and cutoff renaming graphs.
    Identity is also the exact raw-term grammar required by LInstantiate. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BitAccess ArithmeticGraphs ArithmeticSemantics TraceFormulas
  EAProofSyntaxAtoms EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables
  EAProofSyntaxTransformTerm EAProofSyntaxTransformTermCorrect EAProofSyntaxTransformTermGuards.
Set Implicit Arguments.
Open Scope N_scope.

Definition eapt_lift_variable := eapt_pform eap_var_pattern zero zero (add (Var 1) (Var 2)) (Var 0).
Definition eapt_rename_variable :=
  Or (And (Not (le (Var 2) (Var 1))) (eapt_pform eap_var_pattern zero zero (Var 1) (Var 0)))
    (And (le (Var 2) (Var 1)) (eapt_pform eap_var_pattern zero zero (succ (Var 1)) (Var 0))).
Definition eapt_ren_map (cut : N) (i : nat) := if N.of_nat i <? cut then i else S i.

Definition eapt_lift_term_formula amount source output :=
  eapt_term_graph eapt_lift_variable zero amount source output.
Definition eapt_ren_term_formula cutoff source output :=
  eapt_term_graph eapt_rename_variable zero cutoff source output.
Definition eapt_raw_term_formula source := eapt_lift_term_formula zero source source.

Lemma eapt_lift_variable_delta0 : delta0b TEA eapt_lift_variable = true.
Proof. reflexivity. Qed.
Lemma eapt_rename_variable_delta0 : delta0b TEA eapt_rename_variable = true.
Proof. reflexivity. Qed.
Lemma eapt_lift_variable_bounded : bounded eapt_lift_variable.
Proof. exact (proj2 (proj1 (delta0b_correct TEA _) eapt_lift_variable_delta0)). Qed.
Lemma eapt_rename_variable_bounded : bounded eapt_rename_variable.
Proof. exact (proj2 (proj1 (delta0b_correct TEA _) eapt_rename_variable_delta0)). Qed.

Theorem eapt_lift_variable_correct r d n o : eapt_variable eapt_lift_variable r d n o <->
  o = eapt_termcode (Var (N.to_nat d + N.to_nat n)).
Proof.
  unfold eapt_variable, eapt_lift_variable. rewrite eapt_pform_denote.
  change (eapt_prel eap_var_pattern 0 0 (n+d) o <->
    o = eapt_termcode (Var (N.to_nat d + N.to_nat n))).
  rewrite eapt_var_relation, N2Nat.inj_add, Nat.add_comm. reflexivity.
Qed.

Theorem eapt_rename_variable_correct r d n o : eapt_variable eapt_rename_variable r d n o <->
  o = eapt_termcode (Var (eapt_ren_map d (N.to_nat n))).
Proof.
  unfold eapt_variable, eapt_rename_variable. rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec, arithmetic_bounded_and; [apply B_Not, B_Rel2|apply eapt_pform_bounded]).
  rewrite !conjunction_denote by (apply bounded_formula_denote_dec;
    first [apply B_Not, B_Rel2|apply B_Rel2|apply eapt_pform_bounded]).
  rewrite !eapt_pform_denote. cbn [formula_denote term_denote eapt_values le succ arithmetic_fn1 Nat.eqb].
  rewrite !eapt_var_relation. unfold eapt_ren_map. rewrite N2Nat.id, N2Nat.inj_succ.
  destruct (n <? d) eqn:Hnd; [apply N.ltb_lt in Hnd|apply N.ltb_ge in Hnd]; intuition lia.
Qed.

Lemma eapt_ren_map_zero i : eapt_ren_map 0 i = S i.
Proof. unfold eapt_ren_map. destruct (N.of_nat i <? 0) eqn:H; [apply N.ltb_lt in H; lia|reflexivity]. Qed.
Lemma eapt_ren_map_successor d i : eapt_ren_map (N.succ d) i = up_ren (eapt_ren_map d) i.
Proof.
  destruct i as [|i]; unfold eapt_ren_map, up_ren.
  - cbn [N.of_nat]. destruct (0 <? N.succ d) eqn:H; [reflexivity|apply N.ltb_ge in H; lia].
  - rewrite Nat2N.inj_succ. destruct (N.of_nat i <? d) eqn:H,
      (N.succ (N.of_nat i) <? N.succ d) eqn:K; try reflexivity;
      apply N.ltb_lt in H || apply N.ltb_ge in H;
      apply N.ltb_lt in K || apply N.ltb_ge in K; lia.
Qed.

Theorem eapt_lift_term_correct rho amount source output :
  formula_denote rho (eapt_lift_term_formula amount source output) <-> exists t,
    term_denote rho source = eapt_termcode t /\
    term_denote rho output = eapt_termcode (ren_term (fun i => (N.to_nat (term_denote rho amount)+i)%nat) t).
Proof.
  unfold eapt_lift_term_formula. rewrite (@eapt_term_graph_correct rho eapt_lift_variable zero amount source output
    (fun i => Var (N.to_nat (term_denote rho amount)+i)%nat)
    eapt_lift_variable_bounded (eapt_lift_variable_correct 0 (term_denote rho amount))).
  unfold eapt_term_relation. setoid_rewrite <- ren_term_as_subst. reflexivity.
Qed.

Theorem eapt_ren_term_correct rho cutoff source output :
  formula_denote rho (eapt_ren_term_formula cutoff source output) <-> exists t,
    term_denote rho source = eapt_termcode t /\
    term_denote rho output = eapt_termcode (ren_term (eapt_ren_map (term_denote rho cutoff)) t).
Proof.
  unfold eapt_ren_term_formula. rewrite (@eapt_term_graph_correct rho eapt_rename_variable zero cutoff source output
    (fun i => Var (eapt_ren_map (term_denote rho cutoff) i))
    eapt_rename_variable_bounded (eapt_rename_variable_correct 0 (term_denote rho cutoff))).
  unfold eapt_term_relation. setoid_rewrite <- ren_term_as_subst. reflexivity.
Qed.

Theorem eapt_raw_term_correct rho source : formula_denote rho (eapt_raw_term_formula source) <->
  exists t, term_denote rho source = eapt_termcode t.
Proof.
  unfold eapt_raw_term_formula. rewrite eapt_lift_term_correct.
  cbn [term_denote zero N.to_nat]. setoid_rewrite ren_term_id. split.
  - intros [t [H _]]. now exists t.
  - intros [t H]. exists t. auto.
Qed.

Theorem eapt_ren_term_shift rho source output :
  formula_denote rho (eapt_ren_term_formula zero source output) <-> exists t,
    term_denote rho source = eapt_termcode t /\ term_denote rho output = eapt_termcode (ren_term S t).
Proof.
  rewrite eapt_ren_term_correct. assert (E : forall t, ren_term (eapt_ren_map 0) t = ren_term S t).
  { intro t. apply ren_term_ext, eapt_ren_map_zero. }
  cbn [term_denote zero]. now setoid_rewrite E.
Qed.

Theorem eapt_lift_term_delta0 amount source output : term_wf TEA amount = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  delta0b TEA (eapt_lift_term_formula amount source output) = true.
Proof. intros. apply eapt_term_graph_delta0; assumption || reflexivity. Qed.
Theorem eapt_ren_term_delta0 cutoff source output : term_wf TEA cutoff = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  delta0b TEA (eapt_ren_term_formula cutoff source output) = true.
Proof. intros. apply eapt_term_graph_delta0; assumption || reflexivity. Qed.
Theorem eapt_raw_term_delta0 source : term_wf TEA source = true ->
  delta0b TEA (eapt_raw_term_formula source) = true.
Proof. intro H. apply eapt_lift_term_delta0; assumption || reflexivity. Qed.

Example eapt_ren_term_template_scoped : scoped 3 (eapt_ren_term_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.
Example eapt_lift_term_template_scoped : scoped 3 (eapt_lift_term_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.

Print Assumptions eapt_lift_term_correct.
Print Assumptions eapt_ren_term_correct.
Print Assumptions eapt_raw_term_correct.
Print Assumptions eapt_ren_term_delta0.
