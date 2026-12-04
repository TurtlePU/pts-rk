(** Exact subst0 on the frozen syntax, including capture avoidance below All
    and raw replacement terms that are discarded by the source formula. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs ArithmeticSemantics TraceFormulas
  EAProofSyntaxAtoms EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTerm EAProofSyntaxTransformTermCorrect
  EAProofSyntaxTransformTermGuards EAProofSyntaxTransformTermInstances
  EAProofSyntaxTransformFormula EAProofSyntaxTransformFormulaCorrect EAProofSyntaxTransformFormulaGuards.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint eapt_substitution t (k : nat) : nat -> term :=
  match k with O => single t | S j => up_subst (eapt_substitution t j) end.

Lemma eapt_substitution_below t k i : (i < k)%nat -> eapt_substitution t k i = Var i.
Proof.
  revert i. induction k; intros i H; [lia|]. destruct i; [reflexivity|].
  cbn [eapt_substitution up_subst]. rewrite IHk by lia. reflexivity.
Qed.
Lemma eapt_substitution_at t k :
  eapt_substitution t k k = ren_term (fun i => (k+i)%nat) t.
Proof.
  induction k; cbn [eapt_substitution single up_subst].
  - symmetry. apply ren_term_id.
  - rewrite IHk, ren_term_comp. apply ren_term_ext. intro i. lia.
Qed.
Lemma eapt_substitution_above t k i : (k < i)%nat ->
  eapt_substitution t k i = Var (Nat.pred i).
Proof.
  revert i. induction k; intros i H; destruct i; try lia; [reflexivity|].
  cbn [eapt_substitution up_subst]. rewrite IHk by lia. destruct i; [lia|reflexivity].
Qed.

Definition eapt_subst_variable :=
  Or (And (Not (le (Var 2) (Var 1))) (eapt_pform eap_var_pattern zero zero (Var 1) (Var 0)))
    (Or (And (Eq (Var 1) (Var 2)) (eapt_lift_term_formula (Var 2) (Var 3) (Var 0)))
      (bounded_exists (Var 1)
        (And (Eq (Var 2) (succ (Var 0)))
          (And (le (Var 3) (Var 0)) (eapt_pform eap_var_pattern zero zero (Var 0) (Var 1)))))).

Definition eapt_subst0_formula replacement source output :=
  And (eapt_raw_term_formula replacement)
    (eapt_formula_graph eapt_subst_variable replacement zero source output).

Lemma eapt_subst_variable_delta0 : delta0b TEA eapt_subst_variable = true.
Proof. reflexivity. Qed.
Lemma eapt_subst_variable_bounded : bounded eapt_subst_variable.
Proof. exact (proj2 (proj1 (delta0b_correct TEA _) eapt_subst_variable_delta0)). Qed.

Lemma eapt_lift_exact rho amount source output t : term_denote rho source = eapt_termcode t ->
  (formula_denote rho (eapt_lift_term_formula amount source output) <->
    term_denote rho output = eapt_termcode (ren_term (fun i => (N.to_nat (term_denote rho amount)+i)%nat) t)).
Proof.
  intro Ht. rewrite eapt_lift_term_correct. split.
  - intros [u [Hu Ho]]. assert (u=t) by (apply eapt_termcode_injective; congruence). now subst u.
  - intro Ho. exists t. auto.
Qed.

Lemma eapt_subst_above_denote rho :
  formula_denote rho
    (bounded_exists (Var 1) (And (Eq (Var 2) (succ (Var 0)))
      (And (le (Var 3) (Var 0)) (eapt_pform eap_var_pattern zero zero (Var 0) (Var 1))))) <->
  exists j, j <= rho 1%nat /\ rho 1%nat = N.succ j /\ rho 2%nat <= j /\
    rho 0%nat = eapt_termcode (Var (N.to_nat j)).
Proof.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply B_Eq|apply arithmetic_bounded_and; [apply B_Rel2|apply eapt_pform_bounded]]).
  do 2 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    repeat first [apply arithmetic_bounded_and|apply B_Eq|apply B_Rel2|apply eapt_pform_bounded])).
  setoid_rewrite eapt_pform_denote. cbn [formula_denote term_denote extend_valuation le Nat.eqb zero succ arithmetic_fn1].
  setoid_rewrite eapt_var_relation. reflexivity.
Qed.

Theorem eapt_subst_variable_correct t d n o : eapt_variable eapt_subst_variable (eapt_termcode t) d n o <->
  o = eapt_termcode (eapt_substitution t (N.to_nat d) (N.to_nat n)).
Proof.
  unfold eapt_variable, eapt_subst_variable.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply B_Not, B_Rel2|apply eapt_pform_bounded]).
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply B_Eq|apply eapt_term_graph_bounded, eapt_lift_variable_bounded]).
  do 2 (rewrite conjunction_denote by (apply bounded_formula_denote_dec;
    first [apply B_Not, B_Rel2|apply B_Eq|apply eapt_pform_bounded
      |apply eapt_term_graph_bounded, eapt_lift_variable_bounded])).
  rewrite (eapt_lift_exact (eapt_values (eapt_termcode t) d n o) (Var 2) (Var 3) (Var 0) eq_refl),
    eapt_pform_denote, eapt_subst_above_denote.
  cbn [formula_denote term_denote eapt_values le Nat.eqb]. rewrite eapt_var_relation.
  assert (L : forall a b : N, a < b <-> (N.to_nat a < N.to_nat b)%nat).
  { intros. now rewrite <- N.compare_lt_iff, N2Nat.inj_compare, Nat.compare_lt_iff. }
  destruct (N.lt_trichotomy n d) as [Hnd|[E|Hdn]].
  - rewrite eapt_substitution_below by (now apply L). split.
    + intros [[_ H]|[[H _]|[j [Hj [E [Hd H]]]]]]; [exact H|lia|lia].
    + intro H. left. split; [lia|exact H].
  - subst n. rewrite eapt_substitution_at. split.
    + intros [[H _]|[[_ H]|[j [Hj [E [Hd H]]]]]]; [exfalso; apply H; reflexivity|exact H|lia].
    + intro H. right; left. auto.
  - rewrite eapt_substitution_above by (now apply L). split.
    + intros [[H _]|[[H _]|[j [Hj [E [Hd H]]]]]]; try lia.
      rewrite E, N2Nat.inj_succ. exact H.
    + intro H. right; right. exists (N.pred n). assert (E : n = N.succ (N.pred n)) by lia.
      split; [lia|]. split; [exact E|]. split; [lia|].
      rewrite E, N2Nat.inj_succ in H. exact H.
Qed.

Lemma eapt_map_substitute t p d :
  eapt_map (fun k => eapt_substitution t (N.to_nat k)) d p = subst (eapt_substitution t (N.to_nat d)) p.
Proof.
  revert d. induction p; intro d; cbn [eapt_map subst]; rewrite ?IHp, ?IHp1, ?IHp2; try reflexivity.
  now rewrite N2Nat.inj_succ.
Qed.

Theorem eapt_subst0_correct rho replacement source output :
  formula_denote rho (eapt_subst0_formula replacement source output) <-> exists t p,
    term_denote rho replacement = eapt_termcode t /\ formula_wf TH p = true /\
    term_denote rho source = eapt_formcode p /\ term_denote rho output = eapt_formcode (subst0 t p).
Proof.
  unfold eapt_subst0_formula. rewrite conjunction_denote by (apply bounded_formula_denote_dec;
    first [apply eapt_term_graph_bounded, eapt_lift_variable_bounded
      |apply eapt_formula_graph_bounded, eapt_subst_variable_bounded]).
  rewrite eapt_raw_term_correct. split.
  - intros [[t Ht] H].
    apply (proj1 (@eapt_formula_graph_correct rho eapt_subst_variable replacement zero source output
      (fun k => eapt_substitution t (N.to_nat k)) eapt_subst_variable_bounded
      ltac:(rewrite Ht; apply eapt_subst_variable_correct))) in H as [p [Hp [Hsrc Hout]]].
    rewrite eapt_map_substitute in Hout. exists t,p. auto.
  - intros [t [p [Ht [Hp [Hsrc Hout]]]]]. split; [now exists t|].
    apply (proj2 (@eapt_formula_graph_correct rho eapt_subst_variable replacement zero source output
      (fun k => eapt_substitution t (N.to_nat k)) eapt_subst_variable_bounded
      ltac:(rewrite Ht; apply eapt_subst_variable_correct))).
    exists p. split; [exact Hp|]. split; [exact Hsrc|]. now rewrite eapt_map_substitute.
Qed.

Theorem eapt_subst0_delta0 replacement source output : term_wf TEA replacement = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  delta0b TEA (eapt_subst0_formula replacement source output) = true.
Proof.
  intros Hr Hs Ho. pose proof (eapt_raw_term_delta0 replacement Hr) as Hraw.
  pose proof (@eapt_formula_graph_delta0 eapt_subst_variable replacement zero source output
    eapt_subst_variable_delta0 Hr eq_refl Hs Ho) as Hgraph.
  apply delta0b_correct in Hraw as [Wraw Braw]. apply delta0b_correct in Hgraph as [Wgraph Bgraph].
  apply delta0b_correct. split; [now apply eapt_and_language|now apply arithmetic_bounded_and].
Qed.

Example eapt_subst0_template_scoped : scoped 3 (eapt_subst0_formula (Var 0) (Var 1) (Var 2)) = true.
Proof. reflexivity. Qed.

Print Assumptions eapt_subst_variable_correct.
Print Assumptions eapt_subst0_correct.
Print Assumptions eapt_subst0_delta0.
