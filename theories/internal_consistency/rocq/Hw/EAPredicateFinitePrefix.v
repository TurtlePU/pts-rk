(** External finite universal prefixes. Counterexamples and instantiation
    select only the finitely many source parameters; no countable choice is
    needed to transport an accepted Pi1 sentence between models. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories RelationalInterpretation
  EARelationalSemantics EASumSemantics SumRelationalSemantics HFiniteMarginSemantics.
Unset Implicit Arguments.

Lemma eapf_denote_ext M D p rho tau : (forall i, rho i = tau i) ->
  (sum_rel_denote M D rho p <-> sum_rel_denote M D tau p).
Proof.
  revert rho tau. induction p; intros rho tau H; cbn [sum_rel_denote].
  - now rewrite (sum_rel_term_ext M rho tau t H), (sum_rel_term_ext M rho tau t0 H).
  - now rewrite (sum_rel_term_ext M rho tau t H).
  - now rewrite (sum_rel_term_ext M rho tau t H), (sum_rel_term_ext M rho tau t0 H).
  - now rewrite (sum_rel_term_ext M rho tau t H), (sum_rel_term_ext M rho tau t0 H),
      (sum_rel_term_ext M rho tau t1 H).
  - now rewrite (IHp1 rho tau H), (IHp2 rho tau H).
  - now rewrite (IHp rho tau H).
  - assert (E : forall x, sum_rel_denote M D (er_extend M x rho) p <->
        sum_rel_denote M D (er_extend M x tau) p).
    { intro x. apply IHp. intros [|i]; cbn [er_extend]; auto. }
    setoid_rewrite E. reflexivity.
Qed.

Theorem eapf_prefix_denote M D k p rho :
  sum_rel_denote M D rho (hfm_prefix k p) <->
  forall tau, (forall i, i < k -> D (tau i)) ->
    (forall i, tau (k+i) = rho i) -> sum_rel_denote M D tau p.
Proof.
  revert rho. induction k as [|k IH]; intro rho; cbn [hfm_prefix sum_rel_denote].
  - split.
    + intros Hp tau _ He. apply (proj1 (eapf_denote_ext M D p rho tau
        (fun i => eq_sym (He i)))), Hp.
    + intro H. apply (H rho); [intros i Hi; lia|reflexivity].
  - split.
    + intros H tau HD Htail. apply (proj1 (IH (er_extend M (tau k) rho))).
      * apply H, HD. lia.
      * intros i Hi. apply HD. lia.
      * intros [|i]; cbn [er_extend]; [now rewrite Nat.add_0_r|].
        replace (k+S i) with (S k+i) by lia. apply Htail.
    + intros H x Hx. apply (proj2 (IH (er_extend M x rho))).
      intros tau HD Htail. apply H.
      * intros i Hi. destruct (Nat.lt_ge_cases i k) as [Hik|Hik]; [now apply HD|].
        assert (i=k) by lia. subst i. specialize (Htail 0).
        rewrite Nat.add_0_r in Htail. cbn [er_extend] in Htail. now rewrite Htail.
      * intro i. replace (S k+i) with (k+S i) by lia. apply Htail.
Qed.

Theorem eapf_prefix_counterexample M (classic : forall P : Prop, ~~P -> P) D k p rho :
  ~sum_rel_denote M D rho (hfm_prefix k p) ->
  exists tau, (forall i, i < k -> D (tau i)) /\ ~sum_rel_denote M D tau p.
Proof.
  intro Hfalse. apply classic. intro Hnone. apply Hfalse.
  apply (proj2 (eapf_prefix_denote M D k p rho)).
  intros tau HD _. apply classic. intro Hmatrix. apply Hnone. now exists tau.
Qed.

Theorem eapf_translated_prefix_elim M (A : er_algebra M) I k p rho tau :
  scoped 1 (interp_domain I) = true ->
  er_formula_denote M rho (translate I (hfm_prefix k p)) ->
  (forall i, i < k -> eas_domain M (interp_domain I) (tau i)) ->
  (forall i, tau (k+i) = rho i) -> er_formula_denote M tau (translate I p).
Proof.
  revert rho. induction k as [|k IH]; intros rho Hscope Hprefix HD Htail.
  - apply (proj1 (er_formula_valuation_proper M A (translate I p) rho tau
      ltac:(intro i; rewrite <- (Htail i); apply er_eq_refl, A))), Hprefix.
  - apply (IH (er_extend M (tau k) rho) Hscope).
    + apply Hprefix. apply (proj2 (eas_domain_denote M A (interp_domain I)
        (er_extend M (tau k) rho) Hscope)). apply HD. lia.
    + intros i Hi. apply HD. lia.
    + intros [|i]; cbn [er_extend]; [now rewrite Nat.add_0_r|].
      replace (k+S i) with (S k+i) by lia. apply Htail.
Qed.

Theorem eapf_translated_closed_prefix M (A : er_algebra M) I k p tau :
  scoped 1 (interp_domain I) = true ->
  (forall rho, er_formula_denote M rho (translate I (hfm_prefix k p))) ->
  (forall i, i < k -> eas_domain M (interp_domain I) (tau i)) ->
  er_formula_denote M tau (translate I p).
Proof.
  intros Hscope Hvalid HD.
  exact (eapf_translated_prefix_elim M A I k p (fun i => tau (k+i)) tau
    Hscope (Hvalid _) HD ltac:(reflexivity)).
Qed.

Print Assumptions eapf_prefix_counterexample.
Print Assumptions eapf_translated_prefix_elim.
Print Assumptions eapf_translated_closed_prefix.
