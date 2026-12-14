(** Exact predicate-arithmetic semantics for finite natural-number margins.

    The arithmetic atoms are supplied as first-order H formulas. Quantifier
    domains are explicit carrier predicates; no definability or Separation
    principle is assumed for those predicates. The final cut is the subtype
    of the actual intersection of all [h_nat_minus_template n]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation
  HInterpretation HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HNativeLaws.
Unset Implicit Arguments.

Fixpoint hfm_denote (M : h_setoid_structure) (I : relational_interpretation)
    (D : hs_carrier M -> Prop) (rho : hs_valuation M) (p : formula) : Prop :=
  match p with
  | Eq a b => hs_formula_denote M rho (translate I (Eq a b))
  | Rel1 r a => hs_formula_denote M rho (translate I (Rel1 r a))
  | Rel2 r a b => hs_formula_denote M rho (translate I (Rel2 r a b))
  | Rel3 r a b c => hs_formula_denote M rho (translate I (Rel3 r a b c))
  | Imp p q => hfm_denote M I D rho p -> hfm_denote M I D rho q
  | Not p => ~ hfm_denote M I D rho p
  | All p => forall x, D x -> hfm_denote M I D (hs_extend M x rho) p
  end.

(** This is the same atomic interpretation, with the source quantifiers
    left unguarded. It is used only for the fixed bounded matrix. *)
Fixpoint hfm_matrix (I : relational_interpretation) (p : formula) : formula :=
  match p with
  | Eq a b => translate I (Eq a b)
  | Rel1 r a => translate I (Rel1 r a)
  | Rel2 r a b => translate I (Rel2 r a b)
  | Rel3 r a b c => translate I (Rel3 r a b c)
  | Imp p q => Imp (hfm_matrix I p) (hfm_matrix I q)
  | Not p => Not (hfm_matrix I p)
  | All p => All (hfm_matrix I p)
  end.

Theorem hfm_denote_ext M I D p rho tau :
  (forall i, rho i = tau i) ->
  (hfm_denote M I D rho p <-> hfm_denote M I D tau p).
Proof.
  revert rho tau. induction p; intros rho tau H; cbn [hfm_denote].
  all: try (now apply hs_formula_denote_ext).
  - now rewrite (IHp1 rho tau H), (IHp2 rho tau H).
  - now rewrite (IHp rho tau H).
  - split; intros Hp x Hx; apply (IHp (hs_extend M x rho) (hs_extend M x tau));
      try (intros [|j]; cbn; auto); auto.
Qed.

Theorem hfm_matrix_denote M I p rho :
  hs_formula_denote M rho (hfm_matrix I p) <->
  hfm_denote M I (fun _ => True) rho p.
Proof.
  revert rho. induction p; intro rho; cbn [hfm_matrix hfm_denote hs_formula_denote];
    try reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
  - split; intros H x; [intros _|]; apply IHp; auto.
Qed.

Theorem hfm_matrix_language I p :
  interpretation_languageb I = true -> formula_wf TPred p = true ->
  formula_wf TH (hfm_matrix I p) = true.
Proof.
  intros HI. induction p; intro Hp; cbn [hfm_matrix].
  all: try (now apply translate_language).
  - cbn [formula_wf] in *. apply andb_true_iff in Hp as [Hp Hq].
    now rewrite IHp1, IHp2.
  - cbn [formula_wf] in *. now apply IHp.
  - cbn [formula_wf] in *. now apply IHp.
Qed.

Theorem hfm_matrix_scoped I p n :
  interpretation_scopedb I = true -> scoped n p = true ->
  scoped n (hfm_matrix I p) = true.
Proof.
  intro HI. revert n. induction p as [s t|r s|r s t|r s t u|p IHp1 q IHp2|p IHp|p IHp];
    intros n Hp; cbn [hfm_matrix].
  all: try (now apply translate_scoped).
  - cbn [scoped] in *. apply andb_true_iff in Hp as [Hp Hq].
    now rewrite IHp1, IHp2.
  - cbn [scoped] in *. now apply IHp.
  - cbn [scoped] in *. now apply IHp.
Qed.

Lemma hfm_term_ext_scoped M n t rho tau :
  scoped_term n t = true -> (forall i, i < n -> rho i = tau i) ->
  hs_term_denote M rho t = hs_term_denote M tau t.
Proof.
  induction t; intros Hs He; cbn [scoped_term hs_term_denote] in *.
  - apply He. now apply Nat.ltb_lt.
  - reflexivity.
  - destruct n0; cbn; [now apply f_equal, IHt|reflexivity].
  - reflexivity.
Qed.

Theorem hfm_h_ext_scoped M p n rho tau :
  scoped n p = true -> (forall i, i < n -> rho i = tau i) ->
  (hs_formula_denote M rho p <-> hs_formula_denote M tau p).
Proof.
  revert n rho tau.
  induction p as [t t0|r t|r t t0|r t t0 t1|p IHp1 q IHp2|p IHp|p IHp];
    intros n rho tau Hs He; cbn [scoped] in Hs;
    cbn [hs_formula_denote].
  - apply andb_true_iff in Hs as [Ha Hb].
    now rewrite (hfm_term_ext_scoped M n t rho tau Ha He),
      (hfm_term_ext_scoped M n t0 rho tau Hb He).
  - reflexivity.
  - apply andb_true_iff in Hs as [Ha Hb].
    now rewrite (hfm_term_ext_scoped M n t rho tau Ha He),
      (hfm_term_ext_scoped M n t0 rho tau Hb He).
  - reflexivity.
  - apply andb_true_iff in Hs as [Hp Hq].
    now rewrite (IHp1 n rho tau Hp He), (IHp2 n rho tau Hq He).
  - now rewrite (IHp n rho tau Hs He).
  - assert (Hx : forall x i, i < S n ->
      hs_extend M x rho i = hs_extend M x tau i).
    { intros x [|i] Hi; cbn; [reflexivity|apply He; lia]. }
    split; intros H x; apply (IHp (S n) _ _ Hs (Hx x)); apply H.
Qed.

Theorem hfm_denote_ext_scoped M I D p n rho tau :
  interpretation_scopedb I = true -> scoped n p = true ->
  (forall i, i < n -> rho i = tau i) ->
  (hfm_denote M I D rho p <-> hfm_denote M I D tau p).
Proof.
  intro HI. revert n rho tau.
  induction p as [t t0|r t|r t t0|r t t0 t1|p IHp1 q IHp2|p IHp|p IHp];
    intros n rho tau Hs He;
    cbn [hfm_denote].
  all: try (apply (hfm_h_ext_scoped M _ n rho tau);
    [now apply translate_scoped|exact He]).
  - cbn [scoped] in Hs. apply andb_true_iff in Hs as [Hp Hq].
    now rewrite (IHp1 n rho tau Hp He), (IHp2 n rho tau Hq He).
  - cbn [scoped] in Hs. now rewrite (IHp n rho tau Hs He).
  - cbn [scoped] in Hs.
    assert (Hx : forall x i, i < S n ->
      hs_extend M x rho i = hs_extend M x tau i).
    { intros x [|i] Hi; cbn; [reflexivity|apply He; lia]. }
    split; intros H x HD; apply (IHp (S n) _ _ Hs (Hx x)); now apply H.
Qed.

Definition hfm_margin (M : h_setoid_structure) (n : nat) (x : hs_carrier M) : Prop :=
  hss_nat M x /\ hss_rank_margin M n x.

Theorem hfm_translation_denote M (classic : h_classical) n e a m p rho :
  hs_formula_denote M rho (translate (h_nat_interpretation n e a m) p) <->
  hfm_denote M (h_nat_interpretation 0 e a m) (hfm_margin M n) rho p.
Proof.
  revert rho. induction p; intro rho; cbn [translate hfm_denote].
  - reflexivity.
  - reflexivity.
  - destruct n0 as [|[|r]]; reflexivity.
  - destruct n0; reflexivity.
  - cbn [hs_formula_denote]. now rewrite IHp1, IHp2.
  - cbn [hs_formula_denote]. now rewrite IHp.
  - cbn [hs_formula_denote].
    split; intros H x Hx; apply IHp; apply H.
    + apply (proj2 (hss_nat_minus_template_denote M classic n (hs_extend M x rho))). exact Hx.
    + apply (proj1 (hss_nat_minus_template_denote M classic n (hs_extend M x rho))). exact Hx.
Qed.

Definition hfm_downward (M : h_setoid_structure) (D : hs_carrier M -> Prop) : Prop :=
  forall x y, D y -> (hs_membership M x y \/ hs_equality M x y) -> D x.

Theorem hfm_margin_downward M (classic : h_classical) :
  hs_model M -> forall n, hfm_downward M (hfm_margin M n).
Proof.
  intros HM n x y [Hnat Hrank] [Hmem|Heq]; split.
  - eapply hss_nat_member; eauto.
  - eapply hss_rank_margin_member_closed; eauto using hn_rank_core_laws.
  - eapply hss_nat_proper; [exact classic|exact HM| |exact Hnat].
    now apply hs_model_symmetric.
  - eapply hss_rank_margin_proper; [exact classic|exact HM| |exact Hrank].
    now apply hs_model_symmetric.
Qed.

Theorem hfm_core_downward M (classic : h_classical) :
  hs_model M -> hfm_downward M (hss_core_nat M).
Proof.
  intros HM x y [Hy Hr] Hxy. split.
  - exact (proj1 (hfm_margin_downward M classic HM 0 x y (conj Hy (Hr 0)) Hxy)).
  - intro n. exact (proj2 (hfm_margin_downward M classic HM n x y (conj Hy (Hr n)) Hxy)).
Qed.

Theorem hfm_margin_mono M (classic : h_classical) :
  hs_model M -> forall n N x, n <= N -> hfm_margin M N x -> hfm_margin M n x.
Proof.
  intros HM n N x Hle [Hnat Hrank]. split; [exact Hnat|].
  induction Hle; [exact Hrank|].
  apply IHHle. eapply hss_rank_margin_weaken; eauto using hn_rank_core_laws.
Qed.

Theorem hfm_order_denote M (classic : h_classical) e a m D rho s t :
  hfm_denote M (h_nat_interpretation 0 e a m) D rho (Rel2 0 s t) <->
  hs_membership M (hs_term_denote M rho s) (hs_term_denote M rho t) \/
  hs_equality M (hs_term_denote M rho s) (hs_term_denote M rho t).
Proof.
  exact (hss_denote_or M classic rho (mem s t) (Eq s t)).
Qed.

Theorem hfm_bounded_absolute M (classic : h_classical) e a m D p :
  hfm_downward M D -> bounded p -> formula_wf TPred p = true ->
  forall rho, (forall i, D (rho i)) ->
  (hfm_denote M (h_nat_interpretation 0 e a m) D rho p <->
   hfm_denote M (h_nat_interpretation 0 e a m) (fun _ => True) rho p).
Proof.
  intros Hdown Hb. induction Hb; intros Hw rho Hr; cbn [hfm_denote]; try reflexivity.
  - cbn [formula_wf] in Hw. now rewrite (IHHb Hw rho Hr).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    now rewrite (IHHb1 Hp rho Hr), (IHHb2 Hq rho Hr).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    assert (He : forall x, D x -> forall i, D (hs_extend M x rho i)).
    { intros x Hx [|i]; cbn; auto. }
    split; intros Hall x Hx Hle.
    + assert (HDx : D x).
      { apply (Hdown x (rho j) (Hr j)).
        apply (proj1 (hfm_order_denote M classic e a m D _ (Var 0) (Var (S j)))) in Hle.
        exact Hle. }
      apply (proj1 (IHHb Hp _ (He x HDx))). exact (Hall x HDx Hle).
    + apply (proj2 (IHHb Hp _ (He x Hx))). exact (Hall x I Hle).
Qed.

Fixpoint hfm_prefix (k : nat) (p : formula) : formula :=
  match k with 0 => p | S n => All (hfm_prefix n p) end.

Theorem hfm_pi1_decompose p :
  pi1_matrixb p = true -> exists k q, p = hfm_prefix k q /\ bounded q.
Proof.
  induction p; intro Hp.
  all: try (exists 0; eexists; split; [reflexivity|apply boundedb_sound;
    cbn [pi1_matrixb] in Hp; now rewrite orb_false_r in Hp]).
  change (boundedb (All p) || pi1_matrixb p = true) in Hp.
  apply orb_true_iff in Hp as [Hb|Hp].
  - exists 0, (All p). split; [reflexivity|now apply boundedb_sound].
  - destruct (IHp Hp) as [k [q [-> Hb]]]. exists (S k), q. auto.
Qed.

Theorem hfm_prefix_shape k p :
  formula_wf TPred (hfm_prefix k p) = formula_wf TPred p /\
  forall n, scoped n (hfm_prefix k p) = scoped (k + n) p.
Proof.
  induction k; cbn [hfm_prefix formula_wf scoped].
  - split; reflexivity.
  - destruct IHk as [Hw Hs]. split; [exact Hw|].
    intro n. rewrite Hs. f_equal. lia.
Qed.

Theorem hfm_no_closed_bounded p :
  bounded p -> formula_wf TPred p = true -> scoped 0 p = true -> False.
Proof.
  intro Hb. induction Hb; intros Hw Hs; cbn [formula_wf scoped] in *;
    repeat rewrite andb_true_iff in Hw; repeat rewrite andb_true_iff in Hs.
  - destruct Hw as [Ha _]. destruct Hs as [Ha' _].
    destruct (predicate_term_is_variable a Ha) as [i ->]. discriminate.
  - destruct Hw as [_ Ha]. destruct (predicate_term_is_variable a Ha) as [i ->]. discriminate.
  - destruct Hw as [[_ Ha] _]. destruct Hs as [Ha' _].
    destruct (predicate_term_is_variable a Ha) as [i ->]. discriminate.
  - destruct Hw as [[[_ Ha] _] _]. destruct Hs as [[Ha' _] _].
    destruct (predicate_term_is_variable a Ha) as [i ->]. discriminate.
  - now apply IHHb.
  - destruct Hw as [Hp _]. destruct Hs as [Hs _]. now apply IHHb1.
  - destruct Hw as [[[_ _] Ht] _]. destruct Hs as [[_ Ht'] _].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct i; discriminate.
Qed.

Theorem hfm_accepted_decompose p :
  pi1_pred_sentenceb p = true ->
  exists k q, 0 < k /\ p = hfm_prefix k q /\
    bounded q /\ formula_wf TPred q = true /\ scoped k q = true.
Proof.
  unfold pi1_pred_sentenceb. repeat rewrite andb_true_iff.
  intros [[Hw Hc] Hp]. destruct (hfm_pi1_decompose p Hp) as [k [q [-> Hb]]].
  destruct (hfm_prefix_shape k q) as [Hwf Hsc]. rewrite Hwf in Hw.
  unfold closed in Hc. rewrite Hsc, Nat.add_0_r in Hc.
  exists k, q. repeat split; auto.
  destruct k; [exfalso; eapply hfm_no_closed_bounded; eauto|lia].
Qed.

Theorem hfm_prefix_denote M I D k p rho :
  hfm_denote M I D rho (hfm_prefix k p) <->
  forall tau, (forall i, i < k -> D (tau i)) ->
    (forall i, tau (k + i) = rho i) -> hfm_denote M I D tau p.
Proof.
  revert rho. induction k; intro rho; cbn [hfm_prefix hfm_denote].
  - split.
    + intros Hp tau _ He.
      apply (proj1 (hfm_denote_ext M I D p rho tau (fun i => eq_sym (He i)))).
      exact Hp.
    + intro H. apply (H rho); [intros i Hi; lia|reflexivity].
  - split.
    + intros H tau HD Htail. apply (proj1 (IHk (hs_extend M (tau k) rho))).
      * apply H, HD. lia.
      * intros i Hi. apply HD. lia.
      * intros [|i]; cbn [hs_extend]; [now rewrite Nat.add_0_r|].
        replace (k + S i) with (S k + i) by lia. apply Htail.
    + intros H x Hx. apply (proj2 (IHk (hs_extend M x rho))).
      intros tau HD Htail. apply H.
      * intros i Hi. destruct (Nat.lt_ge_cases i k) as [Hik|Hik]; [now apply HD|].
        assert (i = k) by lia. subst i.
        specialize (Htail 0). rewrite Nat.add_0_r in Htail. cbn [hs_extend] in Htail.
        now rewrite Htail.
      * intro i. replace (S k + i) with (k + S i) by lia. apply Htail.
Qed.

Theorem hfm_prefix_counterexample M (classic : h_classical) I D k p rho :
  ~ hfm_denote M I D rho (hfm_prefix k p) ->
  exists tau, (forall i, i < k -> D (tau i)) /\ ~ hfm_denote M I D tau p.
Proof.
  intro Hfalse. apply classic. intro Hnone. apply Hfalse.
  apply (proj2 (hfm_prefix_denote M I D k p rho)).
  intros tau HD _. apply classic. intro Hmatrix. apply Hnone. now exists tau.
Qed.

Definition hfm_cut_carrier (M : h_setoid_structure) :=
  {x : hs_carrier M | hss_core_nat M x}.
Definition hfm_cut_valuation M := nat -> hfm_cut_carrier M.
Definition hfm_cut_project M (rho : hfm_cut_valuation M) : hs_valuation M :=
  fun i => proj1_sig (rho i).
Definition hfm_cut_extend M (x : hfm_cut_carrier M) (rho : hfm_cut_valuation M) :=
  fun i => match i with 0 => x | S j => rho j end.

(** Literal semantics on the subtype carrier. Equality and every arithmetic
    atom are evaluated by the same H formulas in the original model. *)
Fixpoint hfm_cut_denote M I (rho : hfm_cut_valuation M) (p : formula) : Prop :=
  match p with
  | Eq a b => hs_formula_denote M (hfm_cut_project M rho) (translate I (Eq a b))
  | Rel1 r a => hs_formula_denote M (hfm_cut_project M rho) (translate I (Rel1 r a))
  | Rel2 r a b => hs_formula_denote M (hfm_cut_project M rho) (translate I (Rel2 r a b))
  | Rel3 r a b c => hs_formula_denote M (hfm_cut_project M rho) (translate I (Rel3 r a b c))
  | Imp p q => hfm_cut_denote M I rho p -> hfm_cut_denote M I rho q
  | Not p => ~ hfm_cut_denote M I rho p
  | All p => forall x : hfm_cut_carrier M, hfm_cut_denote M I (hfm_cut_extend M x rho) p
  end.

Theorem hfm_cut_denote_exact M I p rho :
  hfm_cut_denote M I rho p <->
  hfm_denote M I (hss_core_nat M) (hfm_cut_project M rho) p.
Proof.
  revert rho. induction p; intro rho; cbn [hfm_cut_denote hfm_denote]; try reflexivity.
  - now rewrite IHp1, IHp2.
  - now rewrite IHp.
  - assert (He : forall x, hfm_denote M I (hss_core_nat M)
        (hfm_cut_project M (hfm_cut_extend M x rho)) p <->
        hfm_denote M I (hss_core_nat M)
          (hs_extend M (proj1_sig x) (hfm_cut_project M rho)) p).
    { intro x. apply hfm_denote_ext. intros [|i]; reflexivity. }
    split.
    + intros H x Hx. apply (proj1 (He (exist _ x Hx))), (proj1 (IHp _)), H.
    + intros H x. apply (proj2 (IHp _)), (proj2 (He x)).
      apply H. exact (proj2_sig x).
Qed.

Definition hfm_cut_valid (I : relational_interpretation) (p : formula) : Prop :=
  forall M : h_setoid_structure, hs_model M ->
  forall anchor : hs_carrier M, hss_core_nat M anchor ->
  forall rho : hfm_cut_valuation M, hfm_cut_denote M I rho p.

Theorem hfm_cut_valid_matrix I k p :
  hfm_cut_valid I (hfm_prefix k p) ->
  forall M, hs_model M -> forall rho : hs_valuation M,
    (forall i, hss_core_nat M (rho i)) -> hfm_denote M I (hss_core_nat M) rho p.
Proof.
  intros Hvalid M HM rho Hr.
  pose (tau := fun i => exist (hss_core_nat M) (rho (k + i)) (Hr (k + i))).
  pose proof (Hvalid M HM (rho 0) (Hr 0) tau) as H.
  apply (proj1 (hfm_cut_denote_exact M I _ tau)) in H.
  exact ((proj1 (hfm_prefix_denote M I (hss_core_nat M) k p _)) H
    rho (fun i _ => Hr i) (fun i => eq_refl)).
Qed.

Print Assumptions hfm_bounded_absolute.
Print Assumptions hfm_accepted_decompose.
Print Assumptions hfm_prefix_counterexample.
Print Assumptions hfm_cut_denote_exact.
Print Assumptions hfm_cut_valid_matrix.
