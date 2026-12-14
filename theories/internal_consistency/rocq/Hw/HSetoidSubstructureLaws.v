(** Transfer of the relevant set axioms to transitive induced structures.
    The separation transfer is only for actual bounded first-order formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidSubstructure.
Unset Implicit Arguments.

Theorem hss_restrict_subset M U a b :
  hss_subset (hs_restrict M U) a b <-> hss_subset M (proj1_sig a) (proj1_sig b).
Proof.
  split; intros H z Hz.
  - exact (H (exist _ z (hsu_transitive U z (proj1_sig a) (proj2_sig a) Hz)) Hz).
  - exact (H (proj1_sig z) Hz).
Qed.

Theorem hss_restrict_empty M U a :
  hss_empty (hs_restrict M U) a <-> hss_empty M (proj1_sig a).
Proof.
  split; intros H z Hz.
  - exact (H (exist _ z (hsu_transitive U z (proj1_sig a) (proj2_sig a) Hz)) Hz).
  - exact (H (proj1_sig z) Hz).
Qed.

Theorem hs_restrict_extensionality M U (classic : h_classical) : hs_model M ->
  forall a b, hs_equality (hs_restrict M U) a b <->
    forall z, hs_membership (hs_restrict M U) z a <-> hs_membership (hs_restrict M U) z b.
Proof.
  intros HM a b. cbn [hs_restrict hs_equality hs_membership].
  rewrite (hs_model_extensionality M classic HM). split.
  - intros H z. apply H.
  - intros H z. split; intro Hz.
    + exact (proj1 (H (exist _ z (hsu_transitive U z (proj1_sig a) (proj2_sig a) Hz))) Hz).
    + exact (proj2 (H (exist _ z (hsu_transitive U z (proj1_sig b) (proj2_sig b) Hz))) Hz).
Qed.

Theorem hs_restrict_hierarchy M U (classic : h_classical) : hs_model M -> forall a b,
  hs_membership (hs_restrict M U) b (hs_hierarchy (hs_restrict M U) a) <->
  exists z, hs_membership (hs_restrict M U) z a /\
    hss_subset (hs_restrict M U) b (hs_hierarchy (hs_restrict M U) z).
Proof.
  intros HM a b. cbn [hs_restrict hs_membership hs_hierarchy proj1_sig].
  rewrite (hs_model_hierarchy M classic HM). split.
  - intros [z [Hz Hsub]]. exists (exist _ z (hsu_transitive U z (proj1_sig a) (proj2_sig a) Hz)).
    split; [exact Hz|]. apply (proj2 (hss_restrict_subset M U _ _)). exact Hsub.
  - intros [z [Hz Hsub]]. exists (proj1_sig z). split; [exact Hz|].
    exact (proj1 (hss_restrict_subset M U _ _) Hsub).
Qed.

Theorem hs_restrict_delta0_separation M U (classic : h_classical) : hs_model M ->
  (forall a b, hsu_domain U b -> hss_subset M a b -> hsu_domain U a) ->
  forall a rho p, delta0b TH p = true ->
  exists y, forall z, hs_membership (hs_restrict M U) z y <->
    hs_membership (hs_restrict M U) z a /\
      hs_formula_denote (hs_restrict M U) (hs_extend (hs_restrict M U) z rho) p.
Proof.
  intros HM Hsubset a rho p Hdelta.
  assert (Hwf : formula_wf TH p = true) by (apply andb_true_iff in Hdelta; tauto).
  assert (Hbounded : bounded p).
  { apply boundedb_sound. apply andb_true_iff in Hdelta. tauto. }
  destruct (hs_model_separation M classic HM (proj1_sig a)
    (hs_restrict_valuation M U rho) p Hwf) as [y Hy].
  assert (Hyin : hsu_domain U y).
  { apply (Hsubset y (proj1_sig a)); [apply proj2_sig|].
    intros z Hz. apply Hy in Hz. tauto. }
  exists (exist _ y Hyin). intro z.
  cbn [hs_restrict hs_membership proj1_sig]. rewrite Hy.
  assert (He : forall n,
    proj1_sig (hs_extend (hs_restrict M U) z rho n) =
    hs_extend M (proj1_sig z) (hs_restrict_valuation M U rho) n).
  { intros [|n]; reflexivity. }
  rewrite <- (hs_bounded_absolute_general M U p Hbounded Hwf _ _ He). reflexivity.
Qed.

Theorem hss_restrict_pow M U a p : hss_pow M (proj1_sig a) (proj1_sig p) ->
  hss_pow (hs_restrict M U) a p.
Proof.
  intros H z. cbn [hs_restrict hs_membership proj1_sig].
  rewrite (H (proj1_sig z)), hss_restrict_subset. reflexivity.
Qed.

Theorem hss_restrict_regularity M U :
  (forall a, (exists z, hs_membership M z a) ->
    exists z, hs_membership M z a /\ forall w, hs_membership M w z -> ~ hs_membership M w a) ->
  forall a, (exists z, hs_membership (hs_restrict M U) z a) ->
    exists z, hs_membership (hs_restrict M U) z a /\
      forall w, hs_membership (hs_restrict M U) w z -> ~ hs_membership (hs_restrict M U) w a.
Proof.
  intros Hreg a [x Hx]. destruct (Hreg (proj1_sig a)) as [z [Hz Hmin]].
  - exists (proj1_sig x). exact Hx.
  - exists (exist _ z (hsu_transitive U z (proj1_sig a) (proj2_sig a) Hz)).
    split; [exact Hz|]. intros w Hw. exact (Hmin (proj1_sig w) Hw).
Qed.

Theorem hss_restrict_v_contains M U : (forall a, hss_subset M a (hs_hierarchy M a)) ->
  forall a, hss_subset (hs_restrict M U) a (hs_hierarchy (hs_restrict M U) a).
Proof. intros H a. apply (proj2 (hss_restrict_subset M U _ _)). apply H. Qed.

Theorem hss_restrict_v_transitive M U : (forall a, hss_transitive M (hs_hierarchy M a)) ->
  forall a, hss_transitive (hs_restrict M U) (hs_hierarchy (hs_restrict M U) a).
Proof.
  intros H a z Hz. apply (proj2 (hss_restrict_subset M U _ _)).
  exact (H (proj1_sig a) (proj1_sig z) Hz).
Qed.

Print Assumptions hs_restrict_extensionality.
Print Assumptions hs_restrict_hierarchy.
Print Assumptions hs_restrict_delta0_separation.
Print Assumptions hss_restrict_pow.
Print Assumptions hss_restrict_regularity.
