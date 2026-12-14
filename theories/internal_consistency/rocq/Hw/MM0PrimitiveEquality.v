(** Equality substitution for arbitrary H formulas, proved by structural
    induction in the original context calculus.  This supplies ax_12 without
    a semantic completeness or equality-substitution oracle. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates HilbertContext
  MM0PrimitiveLogic.
Import ListNotations.
Set Implicit Arguments.

Lemma mmc_eq_refl Gamma a : term_wf TH a = true -> h_context_derives Gamma (Eq a a).
Proof. intro H. apply HC_theorem. eapply object_checker_sound. now apply check_logical_refl. Qed.
Lemma mmc_eq_euclid Gamma a b c : h_context_derives Gamma (Eq a b) ->
  h_context_derives Gamma (Eq a c) -> h_context_derives Gamma (Eq b c).
Proof.
  intros Hab Hac. pose proof (h_context_language Hab) as HW1.
  pose proof (h_context_language Hac) as HW2. cbn in HW1, HW2.
  apply andb_true_iff in HW1 as [Ha Hb]. apply andb_true_iff in HW2 as [_ Hc].
  eapply HC_mp; [eapply HC_mp; [apply HC_theorem; eapply object_checker_sound;
    exact (@check_logical_euclid TH a b c Ha Hb Hc) |exact Hab] |exact Hac].
Qed.
Lemma mmc_eq_sym Gamma a b : h_context_derives Gamma (Eq a b) ->
  h_context_derives Gamma (Eq b a).
Proof.
  intro H. eapply mmc_eq_euclid; [exact H |]. apply mmc_eq_refl.
  pose proof (h_context_language H) as HW. cbn in HW. now apply andb_true_iff in HW as [HW _].
Qed.
Lemma mmc_eq_trans Gamma a b c : h_context_derives Gamma (Eq a b) ->
  h_context_derives Gamma (Eq b c) -> h_context_derives Gamma (Eq a c).
Proof. intros Hab Hbc. exact (@mmc_eq_euclid Gamma b a c (mmc_eq_sym Hab) Hbc). Qed.
Lemma mmc_eq_same_right Gamma a b c : h_context_derives Gamma (Eq a c) ->
  h_context_derives Gamma (Eq b c) -> h_context_derives Gamma (Eq a b).
Proof. intros Hac Hbc. exact (@mmc_eq_trans Gamma a c b Hac (mmc_eq_sym Hbc)). Qed.

Lemma mmc_fn1_congr Gamma f a b : fn1_ok TH f = true ->
  h_context_derives Gamma (Eq a b) -> h_context_derives Gamma (Eq (Fn1 f a) (Fn1 f b)).
Proof.
  intros Hf H. pose proof (h_context_language H) as HW.
  cbn in HW. apply andb_true_iff in HW as [Ha Hb].
  eapply HC_mp; [apply HC_theorem; eapply D_Ax with (a := LFn1 f a b) |exact H].
  unfold axiom_formula. cbn [raw_axiom guard formula_wf term_wf]. now rewrite Hf, Ha, Hb.
Qed.
Lemma mmc_rel2_congr Gamma r a b c d : rel2_ok TH r = true ->
  h_context_derives Gamma (Eq a b) -> h_context_derives Gamma (Eq c d) ->
  h_context_derives Gamma (Iff (Rel2 r a c) (Rel2 r b d)).
Proof.
  intros Hr Hab Hcd. pose proof (h_context_language Hab) as HW1.
  pose proof (h_context_language Hcd) as HW2. cbn in HW1, HW2.
  apply andb_true_iff in HW1 as [Ha Hb]. apply andb_true_iff in HW2 as [Hc Hd].
  eapply HC_mp; [eapply HC_mp; [apply HC_theorem;
    eapply D_Ax with (a := LRel2 r a b c d) |exact Hab] |exact Hcd].
  unfold axiom_formula. cbn [raw_axiom guard formula_wf term_wf Iff And]. now rewrite Hr, Ha, Hb, Hc, Hd.
Qed.

Lemma mmc_eq_equivalent Gamma a a' b b' :
  h_context_derives Gamma (Eq a a') -> h_context_derives Gamma (Eq b b') ->
  mmc_equivalent Gamma (Eq a b) (Eq a' b').
Proof.
  intros Ha Hb.
  assert (R : forall a a' b b', h_context_derives Gamma (Eq a a') ->
    h_context_derives Gamma (Eq b b') -> h_context_derives Gamma (Imp (Eq a b) (Eq a' b'))).
  { intros u u' v v' Hu Hv. pose proof (h_context_language Hu) as HWu.
    pose proof (h_context_language Hv) as HWv. cbn in HWu, HWv.
    apply andb_true_iff in HWu as [Hwu Hwu']. apply andb_true_iff in HWv as [Hwv Hwv'].
    apply h_context_deduction; [cbn; now rewrite Hwu, Hwv |].
    eapply mmc_eq_trans with (b := v); [|now apply mmc_context_cons].
    eapply mmc_eq_euclid with (a := u); [now apply mmc_context_cons |].
    apply HC_assumption; [now left |cbn; now rewrite Hwu, Hwv]. }
  split; [now apply R |apply R; now apply mmc_eq_sym].
Qed.

Lemma mmc_term_ren_equality t : term_wf TH t = true ->
  forall Gamma rho tau,
  (forall n, h_context_derives Gamma (Eq (Var (rho n)) (Var (tau n)))) ->
  h_context_derives Gamma (Eq (ren_term rho t) (ren_term tau t)).
Proof.
  induction t; cbn [term_wf fn0_ok fn2_ok]; intros HW Gamma rho tau Hvars; try discriminate.
  - apply Hvars.
  - apply andb_true_iff in HW as [Hf Ht]. cbn [ren_term].
    apply mmc_fn1_congr; [exact Hf |now apply IHt].
Qed.

Theorem mmc_formula_ren_equivalent p : formula_wf TH p = true ->
  forall Gamma rho tau,
  (forall n, h_context_derives Gamma (Eq (Var (rho n)) (Var (tau n)))) ->
  mmc_equivalent Gamma (ren rho p) (ren tau p).
Proof.
  induction p; cbn [formula_wf rel1_ok rel3_ok]; intros HW Gamma rho tau Hvars; try discriminate.
  - apply andb_true_iff in HW as [Ht Hu]. cbn [ren].
    apply mmc_eq_equivalent; now apply mmc_term_ren_equality.
  - apply andb_true_iff in HW as [HW Hu]. apply andb_true_iff in HW as [Hr Ht].
    cbn [ren]. assert (Hiff : h_context_derives Gamma
      (Iff (Rel2 n (ren_term rho t) (ren_term rho t0)) (Rel2 n (ren_term tau t) (ren_term tau t0)))).
    { apply mmc_rel2_congr; [exact Hr |now apply mmc_term_ren_equality |now apply mmc_term_ren_equality]. }
    split; [now apply mmc_iff_left |now apply mmc_iff_right].
  - apply andb_true_iff in HW as [Hp Hq]. cbn [ren].
    apply mmc_equivalent_imp; [now apply IHp1 |now apply IHp2].
  - cbn [ren]. apply mmc_equivalent_not. now apply IHp.
  - cbn [ren]. apply mmc_equivalent_all. apply IHp; [exact HW |].
    intros [|n]; cbn [up_ren].
    + apply mmc_eq_refl. reflexivity.
    + exact (mmc_context_renaming (Hvars n) S).
Qed.

Print Assumptions mmc_eq_euclid.
Print Assumptions mmc_term_ren_equality.
Print Assumptions mmc_formula_ren_equivalent.
