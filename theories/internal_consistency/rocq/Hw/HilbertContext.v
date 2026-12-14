(** A derived context calculus for the fixed Hilbert system.
    Generalization shifts every open assumption. The deduction theorem and
    elimination of closed, proved assumptions are proved from the original
    K/S/universal schemes; these rules do not enlarge [Provable TH]. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates.
Import ListNotations.
Set Implicit Arguments.

Inductive h_context_derives : list formula -> formula -> Prop :=
| HC_theorem Gamma p : Provable TH p -> h_context_derives Gamma p
| HC_assumption Gamma p :
    In p Gamma -> formula_wf TH p = true -> h_context_derives Gamma p
| HC_mp Gamma p q :
    h_context_derives Gamma (Imp p q) -> h_context_derives Gamma p ->
    h_context_derives Gamma q
| HC_generalize Gamma p :
    h_context_derives (map (ren S) Gamma) p -> h_context_derives Gamma (All p).

Theorem h_context_language Gamma p :
  h_context_derives Gamma p -> formula_wf TH p = true.
Proof.
  intro H; induction H; cbn in *.
  - now apply provable_language in H.
  - assumption.
  - apply andb_true_iff in IHh_context_derives1. tauto.
  - assumption.
Qed.

Lemma h_context_k Gamma p q :
  formula_wf TH p = true -> formula_wf TH q = true ->
  h_context_derives Gamma (Imp p (Imp q p)).
Proof.
  intros Hp Hq. apply HC_theorem. eapply object_checker_sound.
  now apply check_logical_k.
Qed.

Lemma h_context_s Gamma p q r :
  formula_wf TH p = true -> formula_wf TH q = true -> formula_wf TH r = true ->
  h_context_derives Gamma (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r))).
Proof.
  intros Hp Hq Hr. apply HC_theorem. eapply object_checker_sound.
  now apply check_logical_s.
Qed.

Theorem h_context_identity Gamma p :
  formula_wf TH p = true -> h_context_derives Gamma (Imp p p).
Proof.
  intro Hp. apply HC_theorem. eapply object_checker_sound.
  now apply check_logical_identity.
Qed.

Theorem h_context_weaken Gamma p q :
  formula_wf TH p = true -> h_context_derives Gamma q ->
  h_context_derives Gamma (Imp p q).
Proof.
  intros Hp Hq. eapply HC_mp; [apply h_context_k|exact Hq];
    [now apply h_context_language in Hq|exact Hp].
Qed.

Theorem h_context_distribute Gamma p q r :
  h_context_derives Gamma (Imp p (Imp q r)) ->
  h_context_derives Gamma (Imp p q) -> h_context_derives Gamma (Imp p r).
Proof.
  intros H1 H2. pose proof (h_context_language H1) as Hw.
  cbn in Hw. repeat rewrite andb_true_iff in Hw.
  eapply HC_mp; [eapply HC_mp; [apply h_context_s|exact H1]|exact H2]; tauto.
Qed.

Theorem h_context_compose Gamma p q r :
  h_context_derives Gamma (Imp p q) -> h_context_derives Gamma (Imp q r) ->
  h_context_derives Gamma (Imp p r).
Proof.
  intros Hpq Hqr. eapply h_context_distribute; [|exact Hpq].
  apply h_context_weaken; [|exact Hqr].
  pose proof (h_context_language Hpq) as Hw. cbn in Hw.
  apply andb_true_iff in Hw. tauto.
Qed.

Theorem h_context_deduction_general Delta q :
  h_context_derives Delta q ->
  forall p Gamma, Delta = p :: Gamma -> formula_wf TH p = true ->
    h_context_derives Gamma (Imp p q).
Proof.
  intro H. induction H as [Delta q Hq|Delta q Hin Hq|
    Delta q r Hqr IHqr Hq IHq|Delta q Hq IHq]; intros p Gamma E Hp; subst Delta.
  - apply h_context_weaken; [exact Hp|now apply HC_theorem].
  - destruct Hin as [E|Hin].
    + subst q. now apply h_context_identity.
    + apply h_context_weaken; [exact Hp|now apply HC_assumption].
  - eapply h_context_distribute; [apply IHqr|apply IHq]; reflexivity || assumption.
  - specialize (IHq (ren S p) (map (ren S) Gamma) eq_refl).
    rewrite formula_wf_ren in IHq. specialize (IHq Hp).
    apply HC_generalize in IHq.
    assert (Hwfq : formula_wf TH q = true) by (eapply h_context_language; exact Hq).
    assert (Hdist : h_context_derives Gamma
      (Imp (All (Imp (ren S p) q)) (Imp (All (ren S p)) (All q)))).
    { apply HC_theorem. eapply object_checker_sound. apply check_logical_all_dist;
        [now rewrite formula_wf_ren|exact Hwfq]. }
    pose proof (HC_mp Hdist IHq) as Hmapped.
    eapply h_context_compose; [|exact Hmapped].
    apply HC_theorem. eapply object_checker_sound. now apply check_logical_vacuous.
Qed.

Theorem h_context_deduction Gamma p q :
  formula_wf TH p = true -> h_context_derives (p :: Gamma) q ->
  h_context_derives Gamma (Imp p q).
Proof. intros Hp H. eapply h_context_deduction_general; eauto. Qed.

Theorem h_context_closed_cut Gamma p :
  h_context_derives Gamma p ->
  (forall q, In q Gamma -> closed q = true /\ Provable TH q) -> Provable TH p.
Proof.
  intro H. induction H; intro Hclosed.
  - exact H.
  - apply Hclosed in H. tauto.
  - eapply D_MP; [apply IHh_context_derives1|apply IHh_context_derives2]; exact Hclosed.
  - apply D_Gen. apply IHh_context_derives. intros r Hr.
    apply in_map_iff in Hr as [q [E Hin]]. subst r.
    destruct (Hclosed q Hin) as [Hcl Hq]. rewrite closed_ren by exact Hcl.
    auto.
Qed.

Theorem h_context_empty_provable p :
  h_context_derives [] p -> Provable TH p.
Proof. intro H. eapply h_context_closed_cut; [exact H|intros q Hq; contradiction]. Qed.

Theorem h_context_all_elim Gamma p t :
  h_context_derives Gamma (All p) -> term_wf TH t = true ->
  h_context_derives Gamma (subst0 t p).
Proof.
  intros H Ht. eapply HC_mp; [|exact H]. apply HC_theorem.
  eapply D_Ax with (a := LInstantiate p t).
  unfold axiom_formula, raw_axiom, guard.
  pose proof (h_context_language H) as Hp. cbn in Hp.
  assert (Hsub : formula_wf TH (subst0 t p) = true).
  { unfold subst0. apply formula_wf_subst; [|exact Hp].
    intros [|n]; cbn [single]; [exact Ht|reflexivity]. }
  cbn [formula_wf]. now rewrite Hp, Hsub.
Qed.

Theorem h_context_all_map Gamma p q :
  h_context_derives (map (ren S) Gamma) (Imp p q) ->
  h_context_derives Gamma (Imp (All p) (All q)).
Proof.
  intro H. pose proof (h_context_language H) as Hw.
  cbn in Hw. apply andb_true_iff in Hw as [Hp Hq].
  eapply HC_mp.
  - apply HC_theorem. eapply object_checker_sound. now apply check_logical_all_dist.
  - now apply HC_generalize.
Qed.

Print Assumptions h_context_deduction.
Print Assumptions h_context_closed_cut.
Print Assumptions h_context_empty_provable.
Print Assumptions h_context_all_elim.
