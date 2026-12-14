(** A concrete first-order finite-rank induction argument for the successor-
    level axiom in the alternative EA-set axiomatization. The induction
    supplier is a semantic law for the displayed fixed formula, never
    induction for an arbitrary carrier predicate. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore.
Unset Implicit Arguments.

Theorem hss_subset_refl M a : hss_subset M a a.
Proof. intros x H. exact H. Qed.

Theorem hss_subset_trans M a b c : hss_subset M a b -> hss_subset M b c -> hss_subset M a c.
Proof. intros H1 H2 x Hx. apply H2, H1, Hx. Qed.

Theorem hss_v_monotone M (classic : h_classical) : hs_model M -> forall a b,
  hss_subset M a b -> hss_subset M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intros HM a b Hsub x Hx. apply (proj1 (hs_model_hierarchy M classic HM a x)) in Hx.
  destruct Hx as [z [Hz Hxz]]. apply (proj2 (hs_model_hierarchy M classic HM b x)).
  exists z. split; [now apply Hsub|exact Hxz].
Qed.

Theorem hss_member_v_subset M (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hs_membership M a b -> hss_subset M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intros HM a b H. apply (hss_v_transitive M rank_laws HM b).
  exact (hss_v_member M rank_laws HM a b H).
Qed.

Theorem hss_v_subset_level M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hss_subset M a (hs_hierarchy M b) -> hss_subset M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intros HM a b Hsub x Hx. apply (proj1 (hs_model_hierarchy M classic HM a x)) in Hx.
  destruct Hx as [z [Hz Hxz]]. eapply hss_v_subset_closed; [exact classic|exact HM| |exact Hxz].
  apply (hss_v_hierarchy_closed M rank_laws HM). now apply Hsub.
Qed.

Theorem hss_v_idempotent M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M -> forall a,
  hs_equality M (hs_hierarchy M (hs_hierarchy M a)) (hs_hierarchy M a).
Proof.
  intros HM a. apply (proj2 (hs_model_extensionality M classic HM _ _)). intro x. split.
  - apply (hss_v_subset_level M classic rank_laws HM (hs_hierarchy M a) a).
    apply hss_subset_refl.
  - apply (hss_v_contains M rank_laws HM (hs_hierarchy M a)).
Qed.

Theorem hss_v_successor_pow M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hss_successor M a b -> hss_pow M (hs_hierarchy M a) (hs_hierarchy M b).
Proof.
  intros HM a b Hsucc x. rewrite (hs_model_hierarchy M classic HM b x). split.
  - intros [z [Hz Hxz]]. apply Hsucc in Hz as [E|Hz].
    + intros t Ht. apply (proj1 (hs_model_membership_congruent M classic HM
        t t (hs_hierarchy M z) (hs_hierarchy M a) (hs_model_reflexive M HM t)
        (hs_model_hierarchy_congruent M HM z a E))). now apply Hxz.
    + eapply hss_subset_trans; [exact Hxz|]. eapply hss_member_v_subset; eauto.
  - intro H. exists a. split; [eapply hss_successor_member; eauto|exact H].
Qed.

Theorem hss_empty_v M (classic : h_classical) : hs_model M -> forall a,
  hss_empty M a -> hss_empty M (hs_hierarchy M a).
Proof.
  intros HM a Hempty z Hz. apply (proj1 (hs_model_hierarchy M classic HM a z)) in Hz.
  destruct Hz as [x [Hx _]]. exact (Hempty x Hx).
Qed.

Theorem hss_pow_unique M (classic : h_classical) : hs_model M -> forall a p q,
  hss_pow M a p -> hss_pow M a q -> hs_equality M p q.
Proof.
  intros HM a p q Hp Hq. apply (proj2 (hs_model_extensionality M classic HM p q)).
  intro z. specialize (Hp z). specialize (Hq z). tauto.
Qed.

Definition hss_finite_rank_property M delta := forall x,
  hss_subset M x (hs_hierarchy M delta) ->
  (hs_membership M x (hs_hierarchy M delta) \/
    hs_equality M (hs_hierarchy M x) (hs_hierarchy M delta)) /\
  (hss_empty M x \/ exists y p,
    hs_membership M y (hs_hierarchy M delta) /\
    (hss_pow M y p /\ (hss_subset M p (hs_hierarchy M delta) /\
      hs_equality M (hs_hierarchy M x) (hs_hierarchy M p)))).

Theorem hss_finite_rank_base M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall delta, hss_empty M delta -> hss_finite_rank_property M delta.
Proof.
  intros HM delta Hdelta x Hsub.
  pose proof (hss_empty_v M classic HM delta Hdelta) as HVdelta.
  assert (Hxempty : hss_empty M x) by (intros z Hz; apply (HVdelta z); now apply Hsub).
  split; [right|now left].
  apply (proj2 (hs_model_extensionality M classic HM _ _)). intro z. split; intro Hz.
  - exfalso. exact (hss_empty_v M classic HM x Hxempty z Hz).
  - exfalso. exact (HVdelta z Hz).
Qed.

Theorem hss_finite_rank_step M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall alpha beta, hss_successor M alpha beta -> hss_finite_rank_property M alpha ->
    hss_finite_rank_property M beta.
Proof.
  intros HM alpha beta Hsucc IH x Hx.
  pose proof (hss_successor_member M HM alpha beta Hsucc) as Hab.
  pose proof (hss_v_member M rank_laws HM alpha beta Hab) as HVab.
  pose proof (hss_member_v_subset M rank_laws HM alpha beta Hab) as HVsub.
  pose proof (hss_v_successor_pow M classic rank_laws HM alpha beta Hsucc) as Hpow.
  assert (Hcase : hss_subset M x (hs_hierarchy M alpha) \/
    ~ hss_subset M x (hs_hierarchy M alpha)) by (apply classic; tauto).
  destruct Hcase as [Hxalpha|Hnot].
  - destruct (IH x Hxalpha) as [_ Hlower]. split.
    + left. now apply (proj2 (Hpow x)).
    + destruct Hlower as [Hempty|[y [p [Hy [Hp [Hpsub Heq]]]]]]; [now left|].
      right. exists y, p. split; [now apply HVsub|]. split; [exact Hp|].
      split; [eapply hss_subset_trans; eassumption|exact Heq].
  - assert (Houtside : exists z, hs_membership M z x /\
        ~ hs_membership M z (hs_hierarchy M alpha)).
    { apply classic. intro Hnone. apply Hnot. intros z Hz. apply classic. intro Hznot.
      apply Hnone. exists z. auto. }
    destruct Houtside as [z [Hz Hnout]].
    assert (Hzsub : hss_subset M z (hs_hierarchy M alpha)).
    { apply (proj1 (Hpow z)), Hx, Hz. }
    destruct (proj1 (IH z Hzsub)) as [Hin|Heq]; [contradiction|].
    assert (Hlevel : hs_equality M (hs_hierarchy M x) (hs_hierarchy M beta)).
    { apply (proj2 (hs_model_extensionality M classic HM _ _)). intro t. split.
      - apply (hss_v_subset_level M classic rank_laws HM x beta Hx).
      - intro Ht. apply (proj2 (hs_model_hierarchy M classic HM x t)).
        exists z. split; [exact Hz|]. intros u Hu.
        apply (proj2 (hs_model_membership_congruent M classic HM
          u u (hs_hierarchy M z) (hs_hierarchy M alpha)
          (hs_model_reflexive M HM u) Heq)).
        exact (proj1 (Hpow t) Ht u Hu). }
    split; [now right|]. right. exists (hs_hierarchy M alpha), (hs_hierarchy M beta).
    split; [exact HVab|]. split; [exact Hpow|]. split; [apply hss_subset_refl|].
    eapply hs_model_transitive; [exact HM|exact Hlevel|].
    apply hs_model_symmetric; [exact HM|]. apply hss_v_idempotent; assumption.
Qed.

Print Assumptions hss_v_successor_pow.
Print Assumptions hss_finite_rank_base.
Print Assumptions hss_finite_rank_step.

Definition h_finite_rank_template : formula :=
  All (Imp (subset (Var 0) (vh (Var 1)))
    (And
      (Or (mem (Var 0) (vh (Var 1))) (Eq (vh (Var 0)) (vh (Var 1))))
      (Or (empty (Var 0))
        (Ex (Ex (And (mem (Var 1) (vh (Var 3)))
          (And (h_pow_formula (Var 1) (Var 0))
            (And (subset (Var 0) (vh (Var 3)))
              (Eq (vh (Var 2)) (vh (Var 0))))))))))).

Theorem h_finite_rank_template_language : formula_wf TH h_finite_rank_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem h_finite_rank_template_scoped : scoped 1 h_finite_rank_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hss_finite_rank_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_finite_rank_template <-> hss_finite_rank_property M (rho 0).
Proof.
  unfold h_finite_rank_template, hss_finite_rank_property.
  rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite hss_subset_denote.
  repeat first [progress setoid_rewrite (hss_denote_and M classic)
    |progress setoid_rewrite (hss_denote_or M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)].
  setoid_rewrite hss_denote_mem. setoid_rewrite hss_denote_eq.
  setoid_rewrite hss_empty_denote. setoid_rewrite (hss_pow_formula_denote M classic).
  setoid_rewrite hss_subset_denote. cbn [hs_term_denote hs_extend vh]. reflexivity.
Qed.

(** Only this displayed, formula-definable rank property is inducted over. *)
Record h_finite_rank_induction_laws : Prop := {
  hfri_induction : forall M, hs_model M ->
    (forall a, hss_empty M a -> hss_finite_rank_property M a) ->
    (forall a b, hss_nat M a -> hss_successor M a b ->
       hss_finite_rank_property M a -> hss_finite_rank_property M b) ->
    forall a, hss_nat M a -> hss_finite_rank_property M a
}.

Theorem hss_natural_finite_rank M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (induction_laws : h_finite_rank_induction_laws) :
  hs_model M -> forall delta, hss_nat M delta -> hss_finite_rank_property M delta.
Proof.
  intro HM. apply (hfri_induction induction_laws M HM).
  - apply hss_finite_rank_base; assumption.
  - intros a b _ Hsucc Hprop. eapply hss_finite_rank_step; eauto.
Qed.

Theorem hss_rank_core_successor_level M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (induction_laws : h_finite_rank_induction_laws) :
  hs_model M -> forall x, hss_rank_core M x ->
  hss_empty M x \/ exists y p, hss_rank_core M y /\ hss_rank_core M p /\
    hss_pow M y p /\ hs_equality M (hs_hierarchy M x) (hs_hierarchy M p).
Proof.
  intros HM x [delta [Hdelta Hx]].
  pose proof (hss_natural_finite_rank M classic rank_laws induction_laws HM delta
    (proj1 Hdelta) x (hss_v_transitive M rank_laws HM delta x Hx)) as [_ Hproperty].
  destruct Hproperty as [Hempty|[y [p [Hy [Hp [Hpsub Heq]]]]]]; [now left|].
  right. exists y, p. split; [exists delta; auto|]. split.
  - eapply hss_rank_core_subset_closed; [exact classic|exact HM| |exact Hpsub].
    apply (hss_rank_core_vclosed M rank_laws HM).
    exact (hss_core_nat_in_core M classic rank_laws HM delta Hdelta).
  - auto.
Qed.

Print Assumptions hss_finite_rank_template_denote.
Print Assumptions hss_natural_finite_rank.
Print Assumptions hss_rank_core_successor_level.
