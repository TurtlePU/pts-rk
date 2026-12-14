(** The rank core used in Lemma 5.2. Its suppliers are semantic laws of
    arbitrary original-H models. Native suppliers are assembled in HNativeLaws;
    optional object-calculus certificates live in HDerivedCertificates. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidSubstructure.
Unset Implicit Arguments.

Record h_rank_core_laws : Prop := {
  hrl_v_transitive : forall M, hs_model M -> forall a,
    hss_transitive M (hs_hierarchy M a);
  hrl_v_contains : forall M, hs_model M -> forall a,
    hss_subset M a (hs_hierarchy M a);
  hrl_v_member : forall M, hs_model M -> forall a b,
    hs_membership M a b -> hs_membership M (hs_hierarchy M a) (hs_hierarchy M b);
  hrl_v_hierarchy_closed : forall M, hs_model M -> forall a b,
    hs_membership M a (hs_hierarchy M b) ->
    hs_membership M (hs_hierarchy M a) (hs_hierarchy M b)
}.

Theorem hss_v_transitive M (rank_laws : h_rank_core_laws) : hs_model M -> forall a,
  hss_transitive M (hs_hierarchy M a).
Proof. exact (hrl_v_transitive rank_laws M). Qed.

Theorem hss_v_contains M (rank_laws : h_rank_core_laws) : hs_model M -> forall a,
  hss_subset M a (hs_hierarchy M a).
Proof. exact (hrl_v_contains rank_laws M). Qed.

Theorem hss_v_member M (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hs_membership M a b -> hs_membership M (hs_hierarchy M a) (hs_hierarchy M b).
Proof. exact (hrl_v_member rank_laws M). Qed.

Theorem hss_v_hierarchy_closed M (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hs_membership M a (hs_hierarchy M b) ->
  hs_membership M (hs_hierarchy M a) (hs_hierarchy M b).
Proof. exact (hrl_v_hierarchy_closed rank_laws M). Qed.

Theorem hss_member_in_v M (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hs_membership M a b -> hs_membership M a (hs_hierarchy M b).
Proof. intros HM a b H. exact (hss_v_contains M rank_laws HM b a H). Qed.

Theorem hss_v_subset_closed M (classic : h_classical) : hs_model M -> forall a b c,
  hs_membership M a (hs_hierarchy M c) -> hss_subset M b a ->
  hs_membership M b (hs_hierarchy M c).
Proof.
  intros HM a b c Ha Hsub. apply (proj1 (hs_model_hierarchy M classic HM c a)) in Ha.
  destruct Ha as [z [Hz Hza]]. apply (proj2 (hs_model_hierarchy M classic HM c b)).
  exists z. split; [exact Hz|]. intros x Hx. apply Hza, Hsub, Hx.
Qed.

Theorem hss_member_subset_in_v M (classic : h_classical) (rank_laws : h_rank_core_laws) :
  hs_model M -> forall a b c, hs_membership M a b -> hss_subset M c a ->
  hs_membership M c (hs_hierarchy M b).
Proof.
  intros HM a b c Hab Hca. apply (proj2 (hs_model_hierarchy M classic HM b c)).
  exists a. split; [exact Hab|]. intros z Hz. apply (hss_v_contains M rank_laws HM a).
  now apply Hca.
Qed.

Theorem hss_successor_rank_bound M (classic : h_classical) (rank_laws : h_rank_core_laws) :
  hs_model M -> forall a b c, hs_membership M a c -> hss_successor M a b ->
  hss_subset M b (hs_hierarchy M c).
Proof.
  intros HM a b c Hac Hsucc z Hz.
  pose proof (hss_member_in_v M rank_laws HM a c Hac) as HaV.
  apply Hsucc in Hz as [E|Hza].
  - apply (proj2 (hs_model_membership_congruent M classic HM z a
      (hs_hierarchy M c) (hs_hierarchy M c) E (hs_model_reflexive M HM _))). exact HaV.
  - exact (hss_v_transitive M rank_laws HM c a HaV z Hza).
Qed.

Theorem hss_successor_exists M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall a b, hs_membership M a b -> exists c, hss_successor M a c.
Proof.
  intros HM a b Hab.
  destruct (hs_model_separation M classic HM (hs_hierarchy M b) (fun _ => a)
    (Or (Eq (Var 0) (Var 1)) (mem (Var 0) (Var 1))) eq_refl) as [c Hc].
  exists c. intro z. rewrite Hc, (hss_denote_or M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. split; [tauto|].
  intro Hz. split; [|exact Hz].
  pose proof (hss_member_in_v M rank_laws HM a b Hab) as HaV.
  destruct Hz as [E|Hz].
  - apply (proj2 (hs_model_membership_congruent M classic HM z a
      (hs_hierarchy M b) (hs_hierarchy M b) E (hs_model_reflexive M HM _))). exact HaV.
  - exact (hss_v_transitive M rank_laws HM b a HaV z Hz).
Qed.

Theorem hss_rank_margin_vclosed M (rank_laws : h_rank_core_laws) : hs_model M -> forall n a,
  hss_rank_margin M n a -> hss_rank_margin M n (hs_hierarchy M a).
Proof.
  intros HM n. induction n; intros a H; cbn in *.
  - now apply hs_model_reflexive.
  - destruct H as [b [Hab Hb]]. exists (hs_hierarchy M b). split.
    + eapply hss_v_member; eauto.
    + now apply IHn.
Qed.

Theorem hss_rank_margin_member_closed M (rank_laws : h_rank_core_laws) : hs_model M -> forall n a b,
  hs_membership M a b -> hss_rank_margin M n b -> hss_rank_margin M n a.
Proof.
  intros HM n. induction n; intros a b Hab Hb; cbn in *.
  - now apply hs_model_reflexive.
  - destruct Hb as [c [Hbc Hc]]. exists (hs_hierarchy M c). split.
    + exact (hss_v_transitive M rank_laws HM c b
        (hss_member_in_v M rank_laws HM b c Hbc) a Hab).
    + eapply hss_rank_margin_vclosed; eauto.
Qed.

Theorem hss_rank_margin_subset_closed M (classic : h_classical) (rank_laws : h_rank_core_laws) :
  hs_model M -> forall n a b, hss_subset M a b -> hss_rank_margin M n b ->
  hss_rank_margin M n a.
Proof.
  intros HM n. induction n; intros a b Hab Hb; cbn in *.
  - now apply hs_model_reflexive.
  - destruct Hb as [c [Hbc Hc]]. exists (hs_hierarchy M c). split.
    + eapply hss_member_subset_in_v; eauto.
    + eapply hss_rank_margin_vclosed; eauto.
Qed.

Theorem hss_rank_margin_weaken M (rank_laws : h_rank_core_laws) : hs_model M -> forall n a,
  hss_rank_margin M (S n) a -> hss_rank_margin M n a.
Proof.
  intros HM n a [b [Hab Hb]]. eapply hss_rank_margin_member_closed; eauto.
Qed.

Theorem hss_rank_margin_successor M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall n a b, hss_successor M a b -> hss_rank_margin M (S n) a ->
  hss_rank_margin M n b.
Proof.
  intros HM n a b Hsucc [c [Hac Hc]].
  eapply hss_rank_margin_subset_closed; [exact classic|exact rank_laws|exact HM| |].
  - eapply hss_successor_rank_bound; eauto.
  - eapply hss_rank_margin_vclosed; eauto.
Qed.

Definition hss_core_nat M a : Prop :=
  hss_nat M a /\ forall n, hss_rank_margin M n a.
Definition hss_rank_core M x : Prop :=
  exists a, hss_core_nat M a /\ hs_membership M x (hs_hierarchy M a).

Theorem hss_core_nat_exact M (classic : h_classical) a :
  hss_core_nat M a <-> forall n,
    hs_formula_denote M (fun _ => a) (h_nat_minus_template n).
Proof.
  unfold hss_core_nat. setoid_rewrite (hss_nat_minus_template_denote M classic).
  cbn. split.
  - intros [Hnat Hmargin] n. split; [exact Hnat|apply Hmargin].
  - intro H. split; [exact (proj1 (H 0))|intro n; exact (proj2 (H n))].
Qed.

Theorem hss_core_nat_member M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall a b, hss_core_nat M b -> hs_membership M a b -> hss_core_nat M a.
Proof.
  intros HM a b [Hnat Hmargin] Hab. split.
  - eapply hss_nat_member; eauto.
  - intro n. eapply hss_rank_margin_member_closed; eauto.
Qed.

Theorem hss_core_nat_successor M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall a b, hss_core_nat M a -> hss_successor M a b -> hss_core_nat M b.
Proof.
  intros HM a b [Hnat Hmargin] Hsucc. split.
  - eapply hss_nat_successor; eauto.
  - intro n. eapply hss_rank_margin_successor; eauto.
Qed.

Theorem hss_core_nat_successor_exists M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall a, hss_core_nat M a -> exists b, hss_successor M a b /\ hss_core_nat M b.
Proof.
  intros HM a Ha. destruct (proj2 Ha 1) as [c [Hac _]].
  destruct (hss_successor_exists M classic rank_laws HM a c Hac) as [b Hb].
  exists b. split; [exact Hb|]. eapply hss_core_nat_successor; eauto.
Qed.

Theorem hss_rank_core_transitive M (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hss_rank_core M b -> hs_membership M a b -> hss_rank_core M a.
Proof.
  intros HM a b [c [Hc Hbc]] Hab. exists c. split; [exact Hc|].
  exact (hss_v_transitive M rank_laws HM c b Hbc a Hab).
Qed.

Theorem hss_rank_core_subset_closed M (classic : h_classical) : hs_model M -> forall a b,
  hss_rank_core M b -> hss_subset M a b -> hss_rank_core M a.
Proof.
  intros HM a b [c [Hc Hbc]] Hab. exists c. split; [exact Hc|].
  eapply hss_v_subset_closed; eauto.
Qed.

Theorem hss_rank_core_vclosed M (rank_laws : h_rank_core_laws) : hs_model M -> forall a,
  hss_rank_core M a -> hss_rank_core M (hs_hierarchy M a).
Proof.
  intros HM a [b [Hb Hab]]. exists b. split; [exact Hb|].
  eapply hss_v_hierarchy_closed; eauto.
Qed.

Theorem hss_core_nat_in_core M (classic : h_classical) (rank_laws : h_rank_core_laws) : hs_model M ->
  forall a, hss_core_nat M a -> hss_rank_core M a.
Proof.
  intros HM a Ha. destruct (hss_core_nat_successor_exists M classic rank_laws HM a Ha)
    as [b [Hsucc Hb]]. exists b. split; [exact Hb|].
  apply (hss_member_in_v M rank_laws HM).
  eapply hss_successor_member; eauto.
Qed.

Print Assumptions hss_successor_exists.
Print Assumptions hss_rank_margin_subset_closed.
Print Assumptions hss_core_nat_exact.
Print Assumptions hss_core_nat_successor_exists.
Print Assumptions hss_rank_core_transitive.
Print Assumptions hss_rank_core_vclosed.

Theorem hss_pow_exists_bounded M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a b,
  hs_membership M a b -> exists p, hss_pow M a p /\ hss_subset M p (hs_hierarchy M b).
Proof.
  intros HM a b Hab.
  destruct (hs_model_separation M classic HM (hs_hierarchy M b) (fun _ => a)
    (subset (Var 0) (Var 1)) eq_refl) as [p Hp].
  assert (Hp' : forall z, hs_membership M z p <->
    hs_membership M z (hs_hierarchy M b) /\ hss_subset M z a).
  { intro z. rewrite Hp, hss_subset_denote. reflexivity. }
  exists p. split.
  - intro z. rewrite Hp'. split; [tauto|]. intro Hza. split; [|exact Hza].
    eapply hss_member_subset_in_v; eauto.
  - intros z Hz. apply Hp' in Hz. tauto.
Qed.

Theorem hss_pow_exists_in_level M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a b c,
  hs_membership M a b -> hs_membership M b (hs_hierarchy M c) ->
  exists p, hss_pow M a p /\ hs_membership M p (hs_hierarchy M c).
Proof.
  intros HM a b c Hab Hbc.
  destruct (hss_pow_exists_bounded M classic rank_laws HM a b Hab) as [p [Hp Hbound]].
  exists p. split; [exact Hp|]. eapply hss_v_subset_closed; [exact classic|exact HM| |exact Hbound].
  eapply hss_v_hierarchy_closed; eauto.
Qed.

Theorem hss_rank_core_pow_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a,
  hss_rank_core M a -> exists p, hss_pow M a p /\ hss_rank_core M p.
Proof.
  intros HM a [alpha [Halpha Ha]].
  destruct (hss_core_nat_successor_exists M classic rank_laws HM alpha Halpha)
    as [beta [Hsucc Hbeta]].
  assert (Hlevels : hs_membership M (hs_hierarchy M alpha) (hs_hierarchy M beta)).
  { apply (hss_v_member M rank_laws HM). eapply hss_successor_member; eauto. }
  destruct (hss_pow_exists_in_level M classic rank_laws HM a (hs_hierarchy M alpha) beta
    Ha Hlevels) as [p [Hp Hbound]].
  exists p. split; [exact Hp|]. exists beta. auto.
Qed.

Definition hss_rank_core_substructure M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M)
    anchor (Hanchor : hss_core_nat M anchor) : hs_substructure M :=
  {| hsu_domain := hss_rank_core M;
     hsu_default := anchor;
     hsu_default_in := hss_core_nat_in_core M classic rank_laws HM anchor Hanchor;
     hsu_transitive := hss_rank_core_transitive M rank_laws HM;
     hsu_vclosed := hss_rank_core_vclosed M rank_laws HM |}.

Theorem hss_rank_core_bounded_absolute M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (HM : hs_model M) anchor Hanchor p :
  delta0b TH p = true -> forall rho,
  hs_formula_denote (hs_restrict M
    (hss_rank_core_substructure M classic rank_laws HM anchor Hanchor)) rho p <->
  hs_formula_denote M (hs_restrict_valuation M
    (hss_rank_core_substructure M classic rank_laws HM anchor Hanchor) rho) p.
Proof. apply hs_delta0_absolute. Qed.

Print Assumptions hss_pow_exists_bounded.
Print Assumptions hss_rank_core_pow_total.
Print Assumptions hss_rank_core_substructure.
Print Assumptions hss_rank_core_bounded_absolute.
