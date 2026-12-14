(** Exact Delta0 relationalization in every original EA model. All
    introduced matrix quantifiers are bounded; only the outer cap is new. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeOrder SumRelationalSemantics EAPredicateNormalization EAPredicateCut
  EAPredicateBoundedTermSemantics EAPredicateBoundedSyntax EAPredicateBoundedSemantics
  EAPredicateBoundedUniformTerms EAPredicateBoundedDeltaSyntax EAPredicateBoundedDeltaBounds.
Unset Implicit Arguments.

Lemma epb_term_eval_ext M t rho tau c v : (forall i, rho i = tau i) ->
  (epb_term_eval M rho t c v <-> epb_term_eval M tau t c v).
Proof.
  intro E. revert v. induction t; intro v; cbn [epb_term_eval].
  - now rewrite E.
  - reflexivity.
  - setoid_rewrite IHt. reflexivity.
  - setoid_rewrite IHt1. setoid_rewrite IHt2. reflexivity.
Qed.

Lemma epb_binary_atom_source M (classic : sum_classical) ordered a b f cap rho sigma :
  (forall i, rho (f i) = sigma i) ->
  (forall v, er_term_denote M sigma a v -> epb_term_eval M sigma a (rho cap) v) ->
  (forall v, er_term_denote M sigma b v -> epb_term_eval M sigma b (rho cap) v) ->
  (sum_rel_denote M (fun _ => True) rho (epb_binary_atom ordered a b f cap) <->
    exists x y, er_term_denote M sigma a x /\ er_term_denote M sigma b y /\
      (if ordered then er_order M x y else er_equality M x y)).
Proof.
  intros E Ha Hb. rewrite (epb_binary_atom_denote M classic).
  setoid_rewrite (fun v => epb_term_eval_ext M a (fun i => rho (f i)) sigma (rho cap) v E).
  setoid_rewrite (fun v => epb_term_eval_ext M b (fun i => rho (f i)) sigma (rho cap) v E).
  split; intros [x [y [Hx [Hy Hxy]]]]; exists x,y; split.
  - exact (epb_term_eval_sound M a sigma _ x Hx).
  - split; [exact (epb_term_eval_sound M b sigma _ y Hy)|exact Hxy].
  - exact (Ha x Hx).
  - split; [exact (Hb y Hy)|exact Hxy].
Qed.

Section Equivalence.
Context (M : ea_rel_structure) (classic : sum_classical) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epb_delta_formula_denote p : bounded p -> formula_wf TEA p = true ->
  forall f cap rho sigma, (forall i, rho (f i) = sigma i) ->
  epb_delta_ready M sigma p (rho cap) ->
  (sum_rel_denote M (fun _ => True) rho (epb_delta_formula p f cap) <->
    er_formula_denote M sigma p).
Proof.
  intro HP. induction HP; intros Hw f cap rho sigma E HR; cbn [formula_wf] in Hw;
    cbn [epb_delta_ready] in HR.
  - exact (epb_binary_atom_source M classic false a b f cap rho sigma E (proj1 HR) (proj2 HR)).
  - discriminate.
  - destruct r; [|discriminate].
    exact (epb_binary_atom_source M classic true a b f cap rho sigma E (proj1 HR) (proj2 HR)).
  - discriminate.
  - cbn [epb_delta_formula sum_rel_denote er_formula_denote].
    now rewrite (IHHP Hw f cap rho sigma E HR).
  - apply andb_true_iff in Hw as [Hp Hq]. destruct HR as [Rp Rq].
    cbn [epb_delta_formula sum_rel_denote er_formula_denote].
    now rewrite (IHHP1 Hp f cap rho sigma E Rp), (IHHP2 Hq f cap rho sigma E Rq).
  - apply andb_true_iff in Hw as [_ Hq]. destruct HR as [Ht Hqready].
    assert (EX : forall x i, er_extend M x rho (epn_under f i) = er_extend M x sigma i).
    { intros x [|i]; cbn [epn_under er_extend]; auto. }
    assert (HB : forall x, er_order M x (rho cap) ->
      (sum_rel_denote M (fun _ => True) (er_extend M x rho)
        (epb_binary_atom true (Var 0) t (epn_under f) (S cap)) <->
        er_formula_denote M (er_extend M x sigma) (le (Var 0) t))).
    { intros x Hx. apply (epb_binary_atom_source M classic true (Var 0) t
        (epn_under f) (S cap) (er_extend M x rho) (er_extend M x sigma) (EX x)).
      - intros v Hv. exact (epb_variable_ready M classic HM (er_extend M x sigma) 0
          (rho cap) (rho cap) v Hx (ean_order_reflexive M classic HM (rho cap)) Hv).
      - exact (Ht x). }
    change ((forall x, True -> er_order M x (rho cap) ->
      sum_rel_denote M (fun _ => True) (er_extend M x rho)
        (epb_binary_atom true (Var 0) t (epn_under f) (S cap)) ->
      sum_rel_denote M (fun _ => True) (er_extend M x rho)
        (epb_delta_formula p (epn_under f) (S cap))) <->
      forall x, er_formula_denote M (er_extend M x sigma) (le (Var 0) t) ->
        er_formula_denote M (er_extend M x sigma) p).
    split.
    + intros Hbody x Hbound. destruct (er_term_total M A (er_extend M x sigma) t) as [v Hv].
      pose proof (proj1 (er_le_values M A (er_extend M x sigma) (Var 0) t x v
        (er_var_eval M A (er_extend M x sigma) 0) Hv) Hbound) as Hxv.
      assert (Hx : er_order M x (rho cap)).
      { exact (ean_order_transitive M classic HM x v (rho cap) Hxv
          (epb_term_eval_bound M _ t _ v (Ht x v Hv))). }
      apply (proj1 (IHHP Hq (epn_under f) (S cap) (er_extend M x rho)
        (er_extend M x sigma) (EX x) (Hqready x v Hv Hxv))).
      exact (Hbody x I Hx (proj2 (HB x Hx) Hbound)).
    + intros Hbody x _ Hx Hbound. apply (proj1 (HB x Hx)) in Hbound.
      destruct (er_term_total M A (er_extend M x sigma) t) as [v Hv].
      pose proof (proj1 (er_le_values M A (er_extend M x sigma) (Var 0) t x v
        (er_var_eval M A (er_extend M x sigma) 0) Hv) Hbound) as Hxv.
      apply (proj2 (IHHP Hq (epn_under f) (S cap) (er_extend M x rho)
        (er_extend M x sigma) (EX x) (Hqready x v Hv Hxv))).
      exact (Hbody x Hbound).
Qed.

Theorem epb_delta_matrix_denote n p f cap rho : delta0b TEA p = true -> scoped n p = true ->
  (sum_rel_denote M (fun _ => True) rho (epb_delta_matrix n p f cap) <->
    er_term_denote M (fun i => rho (f i)) (epb_delta_bound n p) (rho cap) /\
    er_formula_denote M (fun i => rho (f i)) p).
Proof.
  intros HD Hs. apply delta0b_correct in HD as [Hw HP].
  unfold epb_delta_matrix. rewrite (sum_rel_and M classic), (epb_term_graph_denote M classic).
  split.
  - intros [HG H]. pose proof (epb_term_eval_sound M (epb_delta_bound n p) _ _ _ HG) as HB.
    split; [exact HB|].
    apply (proj1 (epb_delta_formula_denote p HP Hw f cap rho (fun i => rho (f i))
      ltac:(reflexivity) (proj1 (epb_delta_bound_ready M classic HM n p _ _ HP Hs HB)))), H.
  - intros [HB H]. destruct (epb_delta_bound_ready M classic HM n p _ _ HP Hs HB) as [HR HG].
    split; [exact HG|].
    apply (proj2 (epb_delta_formula_denote p HP Hw f cap rho (fun i => rho (f i))
      ltac:(reflexivity) HR)), H.
Qed.

Theorem epb_delta_existential_denote n p rho : delta0b TEA p = true -> scoped n p = true ->
  (sum_rel_denote M (fun _ => True) rho (epb_delta_existential n p) <-> er_formula_denote M rho p).
Proof.
  intros HD Hs. unfold epb_delta_existential. rewrite (epn_ex_denote M classic).
  setoid_rewrite (fun C => epb_delta_matrix_denote n p S 0 (er_extend M C rho) HD Hs).
  cbn [er_extend]. split; [intros [C [_ [HC H]]]; exact H|].
  intro H. destruct (er_term_total M A rho (epb_delta_bound n p)) as [C HC]. exists C. auto.
Qed.

Theorem epb_normalize_delta0_denote n p q rho : epb_normalize_delta0 n p = Some q ->
  (sum_rel_denote M (fun _ => True) rho q <-> er_formula_denote M rho p).
Proof.
  intro H. apply epb_normalize_delta0_guard in H as [HD [Hs ->]].
  exact (epb_delta_existential_denote n p rho HD Hs).
Qed.

Lemma epb_negative_relation n p q rho :
  (forall tau, sum_rel_denote M (fun _ => True) tau (Ex q) <-> er_formula_denote M tau p) ->
  (sum_rel_denote M (fun _ => True) rho (epn_all (S n) (Not q)) <->
    er_formula_denote M rho (epn_all n (Not p))).
Proof.
  intro HE. revert rho. induction n; intro rho.
  - rewrite (epn_prefix_dual M classic (fun _ => True) 1 q rho).
    change (~ sum_rel_denote M (fun _ => True) rho (Ex q) <-> ~ er_formula_denote M rho p).
    now rewrite HE.
  - change ((forall x, True -> sum_rel_denote M (fun _ => True) (er_extend M x rho)
      (epn_all (S n) (Not q))) <->
      forall x, er_formula_denote M (er_extend M x rho) (epn_all n (Not p))).
    split; intros H x.
    + exact (proj1 (IHn (er_extend M x rho)) (H x I)).
    + intros _. exact (proj2 (IHn (er_extend M x rho)) (H x)).
Qed.

Theorem epb_delta_negative_denote n p rho : delta0b TEA p = true -> scoped n p = true ->
  (sum_rel_denote M (fun _ => True) rho (epb_delta_negative n p) <->
    er_formula_denote M rho (epn_all n (Not p))).
Proof.
  intros HD Hs. apply epb_negative_relation. intro tau.
  exact (epb_delta_existential_denote n p tau HD Hs).
Qed.

Theorem epb_delta_existential_cut_sound D n p rho : epn_initial_segment M D ->
  delta0b TEA p = true -> scoped n p = true -> epn_values_in M D n rho ->
  sum_rel_denote M D rho (epb_delta_existential n p) -> er_formula_denote M rho p.
Proof.
  intros HD HP Hs HV H. apply (proj1 (epb_delta_existential_denote n p rho HP Hs)).
  pose proof HP as HB. apply delta0b_correct in HB as [_ HB].
  pose proof (epb_delta_matrix_delta0 n p S 0 HB) as HG. apply delta0b_correct in HG as [WG BG].
  exact (epn_ex_cut_sound M classic D (epb_delta_matrix n p S 0) HD BG WG 1 n rho
    ltac:(replace (n+1) with (S n) by lia;
      apply (epb_delta_matrix_scoped n p (S n) S 0 HB Hs); intros; lia) HV H).
Qed.

Theorem epb_delta_negative_cut D n p rho : epn_initial_segment M D ->
  delta0b TEA p = true -> scoped n p = true ->
  sum_rel_denote M (fun _ => True) rho (epb_delta_negative n p) ->
  sum_rel_denote M D rho (epb_delta_negative n p).
Proof.
  intros HD HP Hs H. apply delta0b_correct in HP as [_ HB].
  pose proof (epb_delta_matrix_delta0 n p S 0 HB) as HG. apply delta0b_correct in HG as [WG BG].
  exact (epn_negative_cut M classic D _ _ rho HD BG WG
    (epb_delta_matrix_scoped n p (S n) S 0 HB Hs ltac:(intros; lia) ltac:(lia)) H).
Qed.

End Equivalence.

Print Assumptions epb_delta_formula_denote.
Print Assumptions epb_delta_matrix_denote.
Print Assumptions epb_delta_existential_denote.
Print Assumptions epb_normalize_delta0_denote.
Print Assumptions epb_delta_negative_denote.
Print Assumptions epb_delta_existential_cut_sound.
Print Assumptions epb_delta_negative_cut.
