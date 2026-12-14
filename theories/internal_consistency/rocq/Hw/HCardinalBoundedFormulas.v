(** Actual first-order H formulas for bounded EA assertions on cardinals.
    A bounded cardinal quantifier ranges over subsets of one canonical bound;
    equality of representatives is handled by equinumerosity. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Setoid.
From Hw Require Import Syntax Theories RelationalInterpretation HOrdinalGraphs HSetSemantics
  HSetoidSemantics HSetoidFacts HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets
  HSetoidCardinalRelations HSetoidCardinalEquivalence HSetoidCardinalOperations
  HSetoidCardinalBijections EARelationalSemantics EARelationalModelLaws HCardinalTermEvaluation.
Import ListNotations.
Unset Implicit Arguments.

Definition hcf_pair_formula tag0 tag1 a b R := Ex (Ex
  (And (ren (fun n => match n with 0 => 1 | S k => S (S k) end)
          (hce_term_template tag0 tag1 a))
    (And (ren (fun n => match n with 0 => 0 | S k => S (S k) end)
            (hce_term_template tag0 tag1 b)) R))).
Definition hcf_false := Not (Eq (Var 0) (Var 0)).
Fixpoint hcf_translate tag0 tag1 p : formula :=
  match p with
  | Eq a b => hcf_pair_formula tag0 tag1 a b (hcs_equinumerous_formula (Var 1) (Var 0))
  | Rel2 _ a b => hcf_pair_formula tag0 tag1 a b (h_instance hcs_order_template [Var 1; Var 0])
  | Rel1 _ _ | Rel3 _ _ _ _ => hcf_false
  | Imp p q => Imp (hcf_translate tag0 tag1 p) (hcf_translate tag0 tag1 q)
  | Not p => Not (hcf_translate tag0 tag1 p)
  | All (Imp (Rel2 0 (Var 0) t) q) =>
      Ex (And (hce_term_template tag0 tag1 (ren_term Nat.pred t))
        (All (Imp (subset (Var 0) (Var 1))
          (ren (up_ren S) (hcf_translate (ren_term S tag0) (ren_term S tag1) q)))))
  | All _ => hcf_false
  end.

Lemma hcf_pair_formula_denote M (classic : h_classical) rho t0 t1 a b R :
  hs_formula_denote M rho (hcf_pair_formula t0 t1 a b R) <->
  exists x y, hce_term M (hs_term_denote M rho t0) (hs_term_denote M rho t1) rho a x /\
    hce_term M (hs_term_denote M rho t0) (hs_term_denote M rho t1) rho b y /\
    hs_formula_denote M (hs_extend M y (hs_extend M x rho)) R.
Proof.
  unfold hcf_pair_formula. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_ex M classic). repeat setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite hs_formula_denote_ren. setoid_rewrite (hce_term_template_denote M classic).
  cbn [hs_extend]. reflexivity.
Qed.

Lemma hcf_pair_formula_language t0 t1 a b R :
  term_wf TH t0 = true -> term_wf TH t1 = true -> formula_wf TH R = true ->
  formula_wf TH (hcf_pair_formula t0 t1 a b R) = true.
Proof.
  intros H0 H1 HR. unfold hcf_pair_formula. cbn [Ex And formula_wf].
  rewrite !formula_wf_ren, !hce_term_template_language by assumption. now rewrite HR.
Qed.

Theorem hcf_translate_language p : bounded p -> forall t0 t1,
  term_wf TH t0 = true -> term_wf TH t1 = true -> formula_wf TH (hcf_translate t0 t1 p) = true.
Proof.
  intro H. induction H; intros t0 t1 HT0 HT1; cbn [hcf_translate]; try reflexivity.
  - apply hcf_pair_formula_language; auto.
  - apply hcf_pair_formula_language; auto.
  - cbn [formula_wf]. now apply IHbounded.
  - cbn [formula_wf]. now rewrite IHbounded1, IHbounded2.
  - cbn [Ex And formula_wf]. rewrite hce_term_template_language by assumption.
    cbn [subset formula_wf term_wf mem]. rewrite formula_wf_ren. apply IHbounded;
      now rewrite term_wf_ren.
Qed.

Lemma hcf_term_drop_bound M rho t x v : occurs_term 0 t = false ->
  (er_term_denote M (er_extend M x rho) t v <->
   er_term_denote M rho (ren_term Nat.pred t) v).
Proof.
  revert v. induction t; intro v; cbn [occurs_term er_term_denote ren_term].
  - destruct n; [discriminate|reflexivity].
  - reflexivity.
  - intro H. setoid_rewrite (IHt _ H). reflexivity.
  - intro H. apply orb_false_iff in H as [Ha Hb].
    setoid_rewrite (IHt1 _ Ha). setoid_rewrite (IHt2 _ Hb). reflexivity.
Qed.

Lemma hcf_core_projection_extend M tag0 tag1 anchor Hanchor rho
    (x : er_carrier (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) n :
  proj1_sig (er_extend _ x rho n) = hs_extend M (proj1_sig x) (fun k => proj1_sig (rho k)) n.
Proof. destruct n; reflexivity. Qed.

Lemma hcf_equivalence_atom M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (A : er_algebra (hce_cardinal_structure M tag0 tag1 anchor Hanchor))
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) a b :
  (exists x y, hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) a x /\
    hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) b y /\ hcs_equinumerous M x y) <->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho (Eq a b).
Proof.
  split.
  - intros [x [y [Hx [Hy E]]]].
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ a H0 H1
      (fun n => proj2_sig (rho n)) x Hx) as Hxc.
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ b H0 H1
      (fun n => proj2_sig (rho n)) y Hy) as Hyc.
    apply (proj2 (er_eq_values _ A rho a b (exist _ x Hxc) (exist _ y Hyc)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho a x Hxc Hx)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho b y Hyc Hy))), E.
  - intro H. destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ a H0 H1
      (fun n => proj2_sig (rho n))) as [x [Hxc Hx]].
    destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ b H0 H1
      (fun n => proj2_sig (rho n))) as [y [Hyc Hy]].
    exists x, y. split; [exact Hx|]. split; [exact Hy|].
    apply (proj1 (er_eq_values _ A rho a b (exist _ x Hxc) (exist _ y Hyc)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho a x Hxc Hx)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho b y Hyc Hy))), H.
Qed.

Lemma hcf_order_atom M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (A : er_algebra (hce_cardinal_structure M tag0 tag1 anchor Hanchor))
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) a b :
  (exists x y, hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) a x /\
    hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) b y /\ hcs_order M x y) <->
  er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho (le a b).
Proof.
  split.
  - intros [x [y [Hx [Hy E]]]].
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ a H0 H1
      (fun n => proj2_sig (rho n)) x Hx) as Hxc.
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ b H0 H1
      (fun n => proj2_sig (rho n)) y Hy) as Hyc.
    apply (proj2 (er_le_values _ A rho a b (exist _ x Hxc) (exist _ y Hyc)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho a x Hxc Hx)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho b y Hyc Hy))), E.
  - intro H. destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ a H0 H1
      (fun n => proj2_sig (rho n))) as [x [Hxc Hx]].
    destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ b H0 H1
      (fun n => proj2_sig (rho n))) as [y [Hyc Hy]].
    exists x, y. split; [exact Hx|]. split; [exact Hy|].
    apply (proj1 (er_le_values _ A rho a b (exist _ x Hxc) (exist _ y Hyc)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho a x Hxc Hx)
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho b y Hyc Hy))), H.
Qed.

Lemma hcf_core_formula_extend M tag0 tag1 anchor Hanchor rho
    (x : er_carrier (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) p :
  hs_formula_denote M (fun n => proj1_sig (er_extend _ x rho n)) p <->
  hs_formula_denote M (hs_extend M (proj1_sig x) (fun n => proj1_sig (rho n))) p.
Proof. apply hs_formula_denote_ext. intros [|n]; reflexivity. Qed.

Lemma hcf_bounded_all_denote M (classic : h_classical) rho t0 t1 t q :
  hs_formula_denote M rho (hcf_translate t0 t1 (All (Imp (le (Var 0) t) q))) <->
  exists b, hce_term M (hs_term_denote M rho t0) (hs_term_denote M rho t1) rho (ren_term Nat.pred t) b /\
    forall x, hss_subset M x b -> hs_formula_denote M (hs_extend M x rho)
      (hcf_translate (ren_term S t0) (ren_term S t1) q).
Proof.
  cbn [hcf_translate le]. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hce_term_template_denote M classic).
  setoid_rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite hss_subset_denote. setoid_rewrite hs_formula_denote_ren.
  cbn [hs_term_denote hs_extend up_ren].
  assert (Hskip : forall x b,
    hs_formula_denote M (fun n => hs_extend M x (hs_extend M b rho) (up_ren S n))
      (hcf_translate (ren_term S t0) (ren_term S t1) q) <->
    hs_formula_denote M (hs_extend M x rho)
      (hcf_translate (ren_term S t0) (ren_term S t1) q)).
  { intros x b. apply hs_formula_denote_ext. intros [|n]; reflexivity. }
  setoid_rewrite Hskip. reflexivity.
Qed.

Theorem hcf_translate_denote M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (A : er_algebra (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) p :
  bounded p -> formula_wf TEA p = true -> forall t0 t1
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)),
  hs_term_denote M (fun n => proj1_sig (rho n)) t0 = tag0 ->
  hs_term_denote M (fun n => proj1_sig (rho n)) t1 = tag1 ->
  (hs_formula_denote M (fun n => proj1_sig (rho n)) (hcf_translate t0 t1 p) <->
   er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho p).
Proof.
  intro Hb. induction Hb as [a b|r a|r a b|r a b c|p Hb IH|p q Hp IHp Hq IHq|t q Hfresh Hq IHq];
    intros Hw t0 t1 rho E0 E1.
  - cbn [hcf_translate]. rewrite (hcf_pair_formula_denote M classic).
    setoid_rewrite (hcs_equinumerous_formula_denote M classic).
    cbn [hs_term_denote hs_extend]. rewrite E0, E1.
    exact (hcf_equivalence_atom M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 A rho a b).
  - discriminate.
  - destruct r; [|discriminate]. cbn [hcf_translate]. rewrite (hcf_pair_formula_denote M classic).
    setoid_rewrite hss_instance_denote. setoid_rewrite (hcs_order_template_denote M classic).
    cbn [h_slots hs_term_denote hs_extend]. rewrite E0, E1.
    exact (hcf_order_atom M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 A rho a b).
  - discriminate.
  - cbn [hcf_translate er_formula_denote hs_formula_denote]. now rewrite (IH Hw t0 t1 rho E0 E1).
  - apply andb_true_iff in Hw as [Hw1 Hw2]. cbn [hcf_translate er_formula_denote hs_formula_denote].
    now rewrite (IHp Hw1 t0 t1 rho E0 E1), (IHq Hw2 t0 t1 rho E0 E1).
  - apply andb_true_iff in Hw as [_ Hwq].
    change (hs_formula_denote M (fun n => proj1_sig (rho n))
      (hcf_translate t0 t1 (All (Imp (le (Var 0) t) q))) <->
      forall x, er_formula_denote _ (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho) (le (Var 0) t) ->
        er_formula_denote _ (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho) q).
    rewrite (hcf_bounded_all_denote M classic). rewrite E0, E1.
    assert (Hmatrix : forall y : er_carrier (hce_cardinal_structure M tag0 tag1 anchor Hanchor),
      hs_formula_denote M (hs_extend M (proj1_sig y) (fun n => proj1_sig (rho n)))
        (hcf_translate (ren_term S t0) (ren_term S t1) q) <->
      er_formula_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) y rho) q).
    { intro y. rewrite <- (hcf_core_formula_extend M tag0 tag1 anchor Hanchor rho y).
      apply (IHq Hwq (ren_term S t0) (ren_term S t1) (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) y rho));
        rewrite hs_term_denote_ren; assumption. }
    split.
    + intros [b [Hb Hsub]] x Hle.
      pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ (ren_term Nat.pred t) H0 H1
        (fun n => proj2_sig (rho n)) b Hb) as Hbc.
      assert (Hbound : er_term_denote _ (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho) t (exist _ b Hbc)).
      { apply (proj2 (hcf_term_drop_bound _ rho t x (exist _ b Hbc) Hfresh)).
        exact (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1
          rho (ren_term Nat.pred t) b Hbc Hb). }
      apply (er_le_values _ A (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho) (Var 0) t x (exist _ b Hbc)
        (er_eq_refl _ A x) Hbound) in Hle.
      destruct Hle as [y [Hyb Exy]].
      pose proof (hss_rank_core_subset_closed M classic HM y b Hbc Hyb) as Hyc.
      pose proof (proj1 (Hmatrix (exist _ y Hyc)) (Hsub y Hyb)) as Hqy.
      refine (proj1 (er_formula_valuation_proper (hce_cardinal_structure M tag0 tag1 anchor Hanchor) A q (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) (exist _ y Hyc) rho)
        (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) x rho) _) Hqy).
      intros [|n]; cbn [er_extend]; [apply er_eq_sym; [exact A|exact Exy]|apply er_eq_refl, A].
    + intro Hall.
      destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ (ren_term Nat.pred t) H0 H1
        (fun n => proj2_sig (rho n))) as [b [Hbc Hb]].
      exists b. split; [exact Hb|]. intros y Hyb.
      pose proof (hss_rank_core_subset_closed M classic HM y b Hbc Hyb) as Hyc.
      apply (proj2 (Hmatrix (exist _ y Hyc))). apply Hall.
      assert (Hbound : er_term_denote _ (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) (exist _ y Hyc) rho) t (exist _ b Hbc)).
      { apply (proj2 (hcf_term_drop_bound _ rho t (exist _ y Hyc) (exist _ b Hbc) Hfresh)).
        exact (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1
          rho (ren_term Nat.pred t) b Hbc Hb). }
      apply (proj2 (er_le_values _ A (er_extend (hce_cardinal_structure M tag0 tag1 anchor Hanchor) (exist _ y Hyc) rho) (Var 0) t
        (exist _ y Hyc) (exist _ b Hbc) (er_eq_refl _ A _) Hbound)).
      exists y. split; [exact Hyb|].
      exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy HM y Hyc).
Qed.

Print Assumptions hcf_translate_language.
Print Assumptions hcf_term_drop_bound.
Print Assumptions hcf_translate_denote.
