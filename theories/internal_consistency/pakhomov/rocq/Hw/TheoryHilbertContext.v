(** A derived context calculus for the theory-parametric Hilbert system.
    Generalization shifts every open assumption. The deduction theorem and
    elimination of closed, proved assumptions are proved from the original
    K/S/universal schemes; these rules do not enlarge [Provable T]. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Hw Require Import Syntax Hilbert Theories LogicalCertificates.
Import ListNotations.
Set Implicit Arguments.

Section TheoryContext.
Context (T : theory).

Inductive theory_context_derives : list formula -> formula -> Prop :=
| TC_theorem Gamma p : Provable T p -> theory_context_derives Gamma p
| TC_assumption Gamma p :
    In p Gamma -> formula_wf T p = true -> theory_context_derives Gamma p
| TC_mp Gamma p q :
    theory_context_derives Gamma (Imp p q) -> theory_context_derives Gamma p ->
    theory_context_derives Gamma q
| TC_generalize Gamma p :
    theory_context_derives (map (ren S) Gamma) p -> theory_context_derives Gamma (All p).

Theorem theory_context_language Gamma p :
  theory_context_derives Gamma p -> formula_wf T p = true.
Proof.
  intro H; induction H; cbn in *.
  - now apply provable_language in H.
  - assumption.
  - apply andb_true_iff in IHtheory_context_derives1. tauto.
  - assumption.
Qed.

Lemma theory_context_k Gamma p q :
  formula_wf T p = true -> formula_wf T q = true ->
  theory_context_derives Gamma (Imp p (Imp q p)).
Proof.
  intros Hp Hq. apply TC_theorem. eapply object_checker_sound.
  now apply check_logical_k.
Qed.

Lemma theory_context_s Gamma p q r :
  formula_wf T p = true -> formula_wf T q = true -> formula_wf T r = true ->
  theory_context_derives Gamma (Imp (Imp p (Imp q r)) (Imp (Imp p q) (Imp p r))).
Proof.
  intros Hp Hq Hr. apply TC_theorem. eapply object_checker_sound.
  now apply check_logical_s.
Qed.

Theorem theory_context_identity Gamma p :
  formula_wf T p = true -> theory_context_derives Gamma (Imp p p).
Proof.
  intro Hp. apply TC_theorem. eapply object_checker_sound.
  now apply check_logical_identity.
Qed.

Theorem theory_context_weaken Gamma p q :
  formula_wf T p = true -> theory_context_derives Gamma q ->
  theory_context_derives Gamma (Imp p q).
Proof.
  intros Hp Hq. eapply TC_mp; [apply theory_context_k|exact Hq];
    [now apply theory_context_language in Hq|exact Hp].
Qed.

Theorem theory_context_distribute Gamma p q r :
  theory_context_derives Gamma (Imp p (Imp q r)) ->
  theory_context_derives Gamma (Imp p q) -> theory_context_derives Gamma (Imp p r).
Proof.
  intros H1 H2. pose proof (theory_context_language H1) as Hw.
  cbn in Hw. repeat rewrite andb_true_iff in Hw.
  eapply TC_mp; [eapply TC_mp; [apply theory_context_s|exact H1]|exact H2]; tauto.
Qed.

Theorem theory_context_compose Gamma p q r :
  theory_context_derives Gamma (Imp p q) -> theory_context_derives Gamma (Imp q r) ->
  theory_context_derives Gamma (Imp p r).
Proof.
  intros Hpq Hqr. eapply theory_context_distribute; [|exact Hpq].
  apply theory_context_weaken; [|exact Hqr].
  pose proof (theory_context_language Hpq) as Hw. cbn in Hw.
  apply andb_true_iff in Hw. tauto.
Qed.

Theorem theory_context_deduction_general Delta q :
  theory_context_derives Delta q ->
  forall p Gamma, Delta = p :: Gamma -> formula_wf T p = true ->
    theory_context_derives Gamma (Imp p q).
Proof.
  intro H. induction H as [Delta q Hq|Delta q Hin Hq|
    Delta q r Hqr IHqr Hq IHq|Delta q Hq IHq]; intros p Gamma E Hp; subst Delta.
  - apply theory_context_weaken; [exact Hp|now apply TC_theorem].
  - destruct Hin as [E|Hin].
    + subst q. now apply theory_context_identity.
    + apply theory_context_weaken; [exact Hp|now apply TC_assumption].
  - eapply theory_context_distribute; [apply IHqr|apply IHq]; reflexivity || assumption.
  - specialize (IHq (ren S p) (map (ren S) Gamma) eq_refl).
    rewrite formula_wf_ren in IHq. specialize (IHq Hp).
    apply TC_generalize in IHq.
    assert (Hwfq : formula_wf T q = true) by (eapply theory_context_language; exact Hq).
    assert (Hdist : theory_context_derives Gamma
      (Imp (All (Imp (ren S p) q)) (Imp (All (ren S p)) (All q)))).
    { apply TC_theorem. eapply object_checker_sound. apply check_logical_all_dist;
        [now rewrite formula_wf_ren|exact Hwfq]. }
    pose proof (TC_mp Hdist IHq) as Hmapped.
    eapply theory_context_compose; [|exact Hmapped].
    apply TC_theorem. eapply object_checker_sound. now apply check_logical_vacuous.
Qed.

Theorem theory_context_deduction Gamma p q :
  formula_wf T p = true -> theory_context_derives (p :: Gamma) q ->
  theory_context_derives Gamma (Imp p q).
Proof. intros Hp H. eapply theory_context_deduction_general; eauto. Qed.

Theorem theory_context_closed_cut Gamma p :
  theory_context_derives Gamma p ->
  (forall q, In q Gamma -> closed q = true /\ Provable T q) -> Provable T p.
Proof.
  intro H. induction H; intro Hclosed.
  - exact H.
  - apply Hclosed in H. tauto.
  - eapply D_MP; [apply IHtheory_context_derives1|apply IHtheory_context_derives2]; exact Hclosed.
  - apply D_Gen. apply IHtheory_context_derives. intros r Hr.
    apply in_map_iff in Hr as [q [E Hin]]. subst r.
    destruct (Hclosed q Hin) as [Hcl Hq]. rewrite closed_ren by exact Hcl.
    auto.
Qed.

Theorem theory_context_empty_provable p :
  theory_context_derives [] p -> Provable T p.
Proof. intro H. eapply theory_context_closed_cut; [exact H|intros q Hq; contradiction]. Qed.

Theorem theory_context_all_elim Gamma p t :
  theory_context_derives Gamma (All p) -> term_wf T t = true ->
  theory_context_derives Gamma (subst0 t p).
Proof.
  intros H Ht. eapply TC_mp; [|exact H]. apply TC_theorem.
  eapply D_Ax with (a := LInstantiate p t).
  unfold axiom_formula, raw_axiom, guard.
  pose proof (theory_context_language H) as Hp. cbn in Hp.
  assert (Hsub : formula_wf T (subst0 t p) = true).
  { unfold subst0. apply formula_wf_subst; [|exact Hp].
    intros [|n]; cbn [single]; [exact Ht|reflexivity]. }
  cbn [formula_wf]. now rewrite Hp, Hsub.
Qed.

Theorem theory_context_all_map Gamma p q :
  theory_context_derives (map (ren S) Gamma) (Imp p q) ->
  theory_context_derives Gamma (Imp (All p) (All q)).
Proof.
  intro H. pose proof (theory_context_language H) as Hw.
  cbn in Hw. apply andb_true_iff in Hw as [Hp Hq].
  eapply TC_mp.
  - apply TC_theorem. eapply object_checker_sound. now apply check_logical_all_dist.
  - now apply TC_generalize.
Qed.

End TheoryContext.

Print Assumptions theory_context_deduction.
Print Assumptions theory_context_closed_cut.
Print Assumptions theory_context_empty_provable.
Print Assumptions theory_context_all_elim.
