(** Removing a fixed finite natural margin by pairs.
    A natural x is either a standard numeral below n, or n successor steps
    above a natural a. If numeral 2*n exists, this gives x=a+b with both
    summands in Nat^-n. Only the exact addition recurrence is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HStandardNumerals HStandardArithmetic HFullNatGraphs HFullNatGraphLaws
  HFiniteMarginSemantics HModelCompleteness.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque hfg_add h_full_nat_add_template.

Fixpoint hmd_successor_chain M n a b : Prop :=
  match n with
  | 0 => hs_equality M b a
  | S k => exists r, hmd_successor_chain M k a r /\ hss_successor M r b
  end.

Theorem hmd_chain_rank M (classic : h_classical) (HM : hs_model M) n a b :
  hmd_successor_chain M n a b -> forall k,
  hss_rank_margin M k b -> hss_rank_margin M (n + k) a.
Proof.
  revert a b. induction n; intros a b Hchain k Hrank.
  - exact (hss_rank_margin_proper M classic HM k b a Hchain Hrank).
  - destruct Hchain as [r [Hchain Hrb]].
    replace (S n + k) with (n + S k) by lia.
    apply (IHn a r Hchain (S k)). exists b. split; [|exact Hrank].
    exact (hss_successor_member M HM r b Hrb).
Qed.

Theorem hmd_chain_margin M (classic : h_classical) (HM : hs_model M) n a b :
  hmd_successor_chain M n a b -> hss_rank_margin M n a.
Proof.
  intro Hchain. rewrite <- (Nat.add_0_r n).
  apply (hmd_chain_rank M classic HM n a b Hchain 0). apply hs_model_reflexive, HM.
Qed.

Theorem hmd_numeral_chain M (classic : h_classical) (HM : hs_model M) k i a b :
  hsn_numeral M i a -> hsn_numeral M (i + k) b -> hmd_successor_chain M k a b.
Proof.
  revert a b. induction k; intros a b Ha Hb.
  - rewrite Nat.add_0_r in Hb. exact (hsn_numeral_unique M classic HM i b a Hb Ha).
  - rewrite Nat.add_succ_r in Hb. destruct Hb as [r [Hr Hrb]].
    exists r. split; [exact (IHk a r Ha Hr)|exact Hrb].
Qed.

Theorem hmd_numeral_margin M (classic : h_classical) (HM : hs_model M) n i bound a b :
  hsn_numeral M i a -> hsn_numeral M bound b -> i + n <= bound -> hss_rank_margin M n a.
Proof.
  intros Ha Hb Hbound.
  destruct (hsn_numeral_below_exists M classic HM bound b Hb (i + n) Hbound) as [c [Hc _]].
  apply (hmd_chain_margin M classic HM n a c).
  exact (hmd_numeral_chain M classic HM n i a c Ha Hc).
Qed.

Theorem hmd_add_numeral_chain M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) n a b c :
  hss_nat M a -> hsn_numeral M n b ->
  (hfg_add M a b c <-> hmd_successor_chain M n a c).
Proof.
  revert a b c. induction n; intros a b c Ha Hb.
  - exact (hfg_add_zero M classic cert HM a b c Ha Hb).
  - destruct Hb as [d [Hd Hdb]].
    rewrite (hfg_add_successor M classic cert HM a d b c Hdb).
    cbn [hmd_successor_chain].
    split; intros [r [Har Hrc]]; exists r; split; try exact Hrc.
    + exact (proj1 (IHn a d r Ha Hd) Har).
    + exact (proj2 (IHn a d r Ha Hd) Har).
Qed.

Theorem hmd_peel_predecessors M (classic : h_classical) (HM : hs_model M) n x :
  hss_nat M x ->
  (exists j, j < n /\ hsn_numeral M j x) \/
  (exists a, hss_nat M a /\ hmd_successor_chain M n a x).
Proof.
  revert x. induction n; intros x Hx.
  - right. exists x. split; [exact Hx|apply hs_model_reflexive, HM].
  - destruct (proj2 Hx x (or_intror (hs_model_reflexive M HM x)))
      as [[y [Hyord Hyx]]|Hxempty].
    + pose proof (hss_nat_member M classic HM x y Hx (hss_successor_member M HM y x Hyx)) as Hy.
      destruct (IHn y Hy) as [[j [Hj Hjy]]|[a [Ha Hay]]].
      * left. exists (S j). split; [lia|]. exists y. auto.
      * right. exists a. split; [exact Ha|]. exists y. auto.
    + left. exists 0. split; [lia|exact Hxempty].
Qed.

Theorem hmd_natural_pair_decomposition M (classic : h_classical) (HM : hs_model M)
    (cert : hfg_add_laws) n :
  (exists t, hsn_numeral M (2 * n) t) -> forall x, hss_nat M x ->
  exists a b, hfm_margin M n a /\ hfm_margin M n b /\ hfg_add M a b x.
Proof.
  intros [t Ht] x Hx.
  destruct (hsn_numeral_below_exists M classic HM (2 * n) t Ht n ltac:(lia)) as [b [Hb _]].
  assert (Hbmargin : hfm_margin M n b).
  { split; [exact (hsn_numeral_natural M classic HM n b Hb)|].
    exact (hmd_numeral_margin M classic HM n n (2 * n) b t Hb Ht ltac:(lia)). }
  destruct (hmd_peel_predecessors M classic HM n x Hx) as [[j [Hj Hnum]]|[a [Ha Hchain]]].
  - destruct (hsn_empty_exists M classic HM) as [z Hz].
    exists x, z. split.
    + split; [exact Hx|]. exact (hmd_numeral_margin M classic HM n j (2 * n) x t Hnum Ht ltac:(lia)).
    + split.
      * split; [exact (hsn_empty_natural M classic HM z Hz)|].
        exact (hmd_numeral_margin M classic HM n 0 (2 * n) z t Hz Ht ltac:(lia)).
      * apply (proj2 (hfg_add_zero M classic cert HM x z x Hx Hz)). apply hs_model_reflexive, HM.
  - exists a, b. split.
    + split; [exact Ha|exact (hmd_chain_margin M classic HM n a x Hchain)].
    + split; [exact Hbmargin|].
      exact (proj2 (hmd_add_numeral_chain M classic HM cert n a b x Ha Hb) Hchain).
Qed.

Definition hmd_decomposition_formula n :=
  Imp (Ex (hsn_numeral_template (2 * n)))
    (All (Imp h_nat_template
      (Ex (Ex (And (instantiate1 (h_nat_minus_template n) (Var 1))
        (And (instantiate1 (h_nat_minus_template n) (Var 0))
          (h_full_nat_add_formula (Var 1) (Var 0) (Var 2)))))))).

Theorem hmd_decomposition_language n : formula_wf TH (hmd_decomposition_formula n) = true.
Proof.
  unfold hmd_decomposition_formula.
  change (formula_wf TH (hsn_numeral_template (2 * n)) &&
    (formula_wf TH h_nat_template &&
      (formula_wf TH (instantiate1 (h_nat_minus_template n) (Var 1)) &&
        (formula_wf TH (instantiate1 (h_nat_minus_template n) (Var 0)) &&
          formula_wf TH (h_full_nat_add_formula (Var 1) (Var 0) (Var 2))))) = true).
  rewrite hsn_numeral_template_language, h_nat_template_language.
  cbn [andb]. apply andb_true_iff. split.
  - apply language_instantiate1; [apply h_nat_minus_template_language|reflexivity].
  - apply andb_true_iff. split.
    + apply language_instantiate1; [apply h_nat_minus_template_language|reflexivity].
    + unfold h_full_nat_add_formula. apply h_instance_language;
        [apply h_full_nat_add_template_language|repeat constructor].
Qed.

Theorem hmd_decomposition_closed n : closed (hmd_decomposition_formula n) = true.
Proof.
  unfold hmd_decomposition_formula.
  change (scoped 1 (hsn_numeral_template (2 * n)) &&
    (scoped 1 h_nat_template &&
      (scoped 3 (instantiate1 (h_nat_minus_template n) (Var 1)) &&
        (scoped 3 (instantiate1 (h_nat_minus_template n) (Var 0)) &&
          scoped 3 (h_full_nat_add_formula (Var 1) (Var 0) (Var 2))))) = true).
  rewrite hsn_numeral_template_scoped, h_nat_template_scoped.
  cbn [andb]. apply andb_true_iff. split.
  - apply scoped_instantiate1; [apply h_nat_minus_template_scoped|reflexivity].
  - apply andb_true_iff. split.
    + apply scoped_instantiate1; [apply h_nat_minus_template_scoped|reflexivity].
    + unfold h_full_nat_add_formula. apply h_instance_scoped;
        [apply h_full_nat_add_template_scoped|repeat constructor].
Qed.

Local Opaque h_full_nat_add_formula hsn_numeral_template h_nat_template h_nat_minus_template instantiate1.
Local Opaque hs_formula_denote.

Theorem hmd_decomposition_denote M (classic : h_classical) n rho :
  hs_formula_denote M rho (hmd_decomposition_formula n) <->
  ((exists t, hsn_numeral M (2 * n) t) -> forall x, hss_nat M x ->
    exists a b, hfm_margin M n a /\ hfm_margin M n b /\ hfg_add M a b x).
Proof.
  unfold hmd_decomposition_formula.
  repeat first [progress setoid_rewrite (hfg_add_formula_denote M)
    |progress setoid_rewrite hss_instantiate1_denote
    |progress setoid_rewrite (hsn_numeral_template_denote M classic)
    |progress setoid_rewrite (hss_nat_minus_template_denote M classic)
    |progress setoid_rewrite (hss_nat_template_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite hss_denote_imp
    |progress setoid_rewrite hss_denote_all].
  cbn [hs_term_denote hs_extend slots1]. reflexivity.
Qed.

Theorem hmd_natural_pair_decomposition_proof (classic : h_classical)
    (cert : hfg_add_laws) n : Provable TH (hmd_decomposition_formula n).
Proof.
  apply (@h_model_semantic_completeness classic _
    (hmd_decomposition_language n) (hmd_decomposition_closed n)).
  intros M HM rho. apply (proj2 (hmd_decomposition_denote M classic n rho)).
  exact (hmd_natural_pair_decomposition M classic HM cert n).
Qed.

Print Assumptions hmd_chain_margin.
Print Assumptions hmd_numeral_margin.
Print Assumptions hmd_add_numeral_chain.
Print Assumptions hmd_peel_predecessors.
Print Assumptions hmd_natural_pair_decomposition.
Print Assumptions hmd_natural_pair_decomposition_proof.
