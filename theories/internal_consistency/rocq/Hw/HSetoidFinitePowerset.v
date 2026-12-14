(** Powersets preserve internal Kuratowski finiteness in the actual rank
    core. The adjoin map is constructed as a first-order definable graph. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations HSetoidFiniteSets HSetoidFiniteImages.
Import ListNotations.
Unset Implicit Arguments.

Theorem hcs_adjoin_unique M (classic : h_classical) : hs_model M -> forall a u b c,
  hcs_adjoin M a u b -> hcs_adjoin M a u c -> hs_equality M b c.
Proof.
  intros HM a u b c Hb Hc. apply (proj2 (hs_model_extensionality M classic HM b c)).
  intro z. specialize (Hb z). specialize (Hc z). tauto.
Qed.

Theorem hcs_adjoin_transport M (classic : h_classical) : hs_model M -> forall a a' u u' b b',
  hs_equality M a a' -> hs_equality M u u' -> hs_equality M b b' ->
  hcs_adjoin M a u b -> hcs_adjoin M a' u' b'.
Proof.
  intros HM a a' u u' b b' Ea Eu Eb H z.
  rewrite <- (hs_model_membership_congruent M classic HM z z b b' (hs_model_reflexive M HM z) Eb).
  rewrite <- (hs_model_membership_congruent M classic HM z z a a' (hs_model_reflexive M HM z) Ea).
  rewrite <- (hs_model_equality_congruent M HM z z u u' (hs_model_reflexive M HM z) Eu).
  apply H.
Qed.

Definition hcs_adjoin_map_member_template :=
  Ex (And (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 5))
      (And (hcs_adjoin_formula (Var 1) (Var 4) (Var 0))
        (h_opair_formula (Var 1) (Var 0) (Var 2)))))).
Definition hcs_adjoin_map M a u b f := forall t, hs_membership M t f <->
  exists x, hs_membership M x a /\ exists y, hs_membership M y b /\
    hcs_adjoin M x u y /\ hcs_opair M x y t.

Theorem hcs_adjoin_map_member_language : formula_wf TH hcs_adjoin_map_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_adjoin_map_member_scoped : scoped 4 hcs_adjoin_map_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_adjoin_map_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_adjoin_map_member_template <->
  exists x, hs_membership M x (rho 1) /\ exists y, hs_membership M y (rho 3) /\
    hcs_adjoin M x (rho 2) y /\ hcs_opair M x y (rho 0).
Proof.
  unfold hcs_adjoin_map_member_template.
  repeat first [progress setoid_rewrite (hcs_adjoin_formula_denote M classic)
    |progress setoid_rewrite (hcs_opair_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_adjoin_map_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u b,
  hss_rank_core M a -> hss_rank_core M b ->
  exists f, hss_rank_core M f /\ hcs_adjoin_map M a u b f.
Proof.
  intros HM a u b Ha Hb.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [p [Hp Hproduct]].
  destruct (hss_rank_core_comprehension M classic HM p
    (fun n => match n with 0 => a | 1 => u | _ => b end)
    hcs_adjoin_map_member_template Hp hcs_adjoin_map_member_language) as [f [Hf Hspec]].
  exists f. split; [exact Hf|]. intro t. rewrite Hspec, (hcs_adjoin_map_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intro H. split; [|exact H].
  destruct H as [x [Hx [y [Hy [Hxy Hop]]]]]. apply (proj2 (Hproduct t)).
  exists x. split; [exact Hx|]. exists y. auto.
Qed.

Theorem hcs_adjoin_map_edge M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u b f,
  hss_rank_core M a -> hss_rank_core M b -> hcs_adjoin_map M a u b f -> forall x y,
  hcs_edge M f x y <-> hs_membership M x a /\ hs_membership M y b /\ hcs_adjoin M x u y.
Proof.
  intros HM a u b f Ha Hb Hmap x y. split.
  - intros [t [Ht Hop]]. apply Hmap in Ht as [v [Hv [w [Hw [Hvw Hvwop]]]]].
    destruct (hcs_opair_injective M classic HM v w x y t Hvwop Hop) as [Ex Ey].
    split; [|split].
    + apply (proj1 (hs_model_membership_congruent M classic HM v x a a Ex (hs_model_reflexive M HM a))). exact Hv.
    + apply (proj1 (hs_model_membership_congruent M classic HM w y b b Ey (hs_model_reflexive M HM b))). exact Hw.
    + exact (hcs_adjoin_transport M classic HM v x u u w y Ex (hs_model_reflexive M HM u) Ey Hvw).
  - intros [Hx [Hy Hxy]].
    pose proof (hss_rank_core_transitive M rank_laws HM x a Ha Hx) as Hxcore.
    pose proof (hss_rank_core_transitive M rank_laws HM y b Hb Hy) as Hycore.
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM x y Hxcore Hycore)
      as [t [Ht Hop]]. exists t. split; [|exact Hop].
    apply (proj2 (Hmap t)). exists x. split; [exact Hx|]. exists y. auto.
Qed.

Theorem hcs_adjoin_map_function M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u b f,
  hss_rank_core M a -> hss_rank_core M b -> hcs_adjoin_map M a u b f ->
  (forall x, hs_membership M x a -> exists y, hs_membership M y b /\ hcs_adjoin M x u y) ->
  hcs_function M f a b.
Proof.
  intros HM a u b f Ha Hb Hmap Htotal.
  pose proof (hcs_adjoin_map_edge M classic rank_laws trichotomy_laws HM a u b f Ha Hb Hmap) as E.
  constructor.
  - intros t Ht. apply Hmap in Ht as [x [Hx [y [Hy [Hxy Hop]]]]]. exists x,y. auto.
  - intros x Hx. destruct (Htotal x Hx) as [y [Hy Hxy]]. exists y. split; [exact Hy|].
    apply (proj2 (E x y)). auto.
  - intros x y z Hy Hz. apply E in Hy as [_ [_ Hxy]]. apply E in Hz as [_ [_ Hxz]].
    exact (hcs_adjoin_unique M classic HM x u y z Hxy Hxz).
Qed.

Theorem hcs_pow_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws) : hs_model M -> forall a p,
  hss_rank_core M a -> hss_pow M a p -> hss_rank_core M p.
Proof.
  intros HM a p Ha Hp.
  destruct (hss_rank_core_pow_total M classic rank_laws HM a Ha) as [q [Hq Hqcore]].
  apply (hss_rank_core_subset_closed M classic HM p q Hqcore). intros z Hz.
  apply (proj2 (Hq z)), (proj1 (Hp z)), Hz.
Qed.

Theorem hcs_remove_core_exists M (classic : h_classical) : hs_model M -> forall a u,
  hss_rank_core M a -> exists b, hss_rank_core M b /\ forall z,
    hs_membership M z b <-> hs_membership M z a /\ ~ hs_equality M z u.
Proof.
  intros HM a u Ha.
  destruct (hss_rank_core_comprehension M classic HM a (fun _ => u)
    (Not (Eq (Var 0) (Var 1))) Ha eq_refl) as [b [Hb Hspec]].
  exists b. split; [exact Hb|]. intro z. rewrite Hspec. reflexivity.
Qed.

Theorem hcs_pow_adjoin_union M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u b p q f r,
  hss_rank_core M q -> hss_rank_core M p -> hss_pow M a p -> hss_pow M b q ->
  hcs_adjoin M a u b -> hcs_adjoin_map M p u q f -> hcs_image M f p r -> hcs_union M p r q.
Proof.
  intros HM a u b p q f r Hqcore Hpcore Hp Hq Hab Hmap Himage.
  pose proof (hcs_adjoin_map_edge M classic rank_laws trichotomy_laws HM p u q f Hpcore Hqcore Hmap) as E.
  intro z. split.
  - intro Hzq. pose proof (proj1 (Hq z) Hzq) as Hzb.
    assert (Hcase : hs_membership M u z \/ ~ hs_membership M u z) by (apply classic; tauto).
    destruct Hcase as [Huz|Hnotuz].
    + right. pose proof (hss_rank_core_transitive M rank_laws HM z q Hqcore Hzq) as Hzcore.
      destruct (hcs_remove_core_exists M classic HM z u Hzcore) as [w [Hwcore Hw]].
      assert (Hwp : hs_membership M w p).
      { apply (proj2 (Hp w)). intros v Hv. destruct (proj1 (Hw v) Hv) as [Hvz Hvu].
        destruct (proj1 (Hab v) (Hzb v Hvz)) as [Hva|Evu]; [exact Hva|contradiction]. }
      assert (Hwuz : hcs_adjoin M w u z).
      { intro v. split.
        - intro Hvz. assert (Hcase' : hs_equality M v u \/ ~ hs_equality M v u) by (apply classic; tauto).
          destruct Hcase' as [Evu|Hvu]; [now right|left; apply (proj2 (Hw v)); auto].
        - intros [Hvw|Evu]; [exact (proj1 (proj1 (Hw v) Hvw))|].
          apply (proj2 (hs_model_membership_congruent M classic HM v u z z Evu (hs_model_reflexive M HM z))). exact Huz. }
      apply (proj2 (Himage z)). exists w. split; [exact Hwp|]. apply (proj2 (E w z)). auto.
    + left. apply (proj2 (Hp z)). intros v Hvz.
      destruct (proj1 (Hab v) (Hzb v Hvz)) as [Hva|Evu]; [exact Hva|]. exfalso. apply Hnotuz.
      apply (proj1 (hs_model_membership_congruent M classic HM v u z z Evu (hs_model_reflexive M HM z))). exact Hvz.
  - intros [Hzp|Hzr].
    + apply (proj2 (Hq z)). intros v Hvz. apply (proj2 (Hab v)). left. exact (proj1 (Hp z) Hzp v Hvz).
    + apply Himage in Hzr as [w [Hwp Hfwz]]. exact (proj1 (proj2 (proj1 (E w z) Hfwz))).
Qed.

Theorem hcs_finite_pow_adjoin M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u b p q,
  hss_rank_core M a -> hss_rank_core M u -> hss_rank_core M b ->
  hss_pow M a p -> hss_pow M b q -> hcs_adjoin M a u b -> hcs_finite M p -> hcs_finite M q.
Proof.
  intros HM a u b p q Ha Hu Hb Hp Hq Hab Hfinite.
  pose proof (hcs_pow_core M classic rank_laws HM a p Ha Hp) as Hpcore.
  pose proof (hcs_pow_core M classic rank_laws HM b q Hb Hq) as Hqcore.
  destruct (hcs_adjoin_map_core_exists M classic rank_laws trichotomy_laws HM p u q Hpcore Hqcore)
    as [f [Hfcore Hmap]].
  assert (Hfunc : hcs_function M f p q).
  { apply (hcs_adjoin_map_function M classic rank_laws trichotomy_laws HM p u q f Hpcore Hqcore Hmap).
    intros x Hxp. pose proof (hss_rank_core_transitive M rank_laws HM x p Hpcore Hxp) as Hxcore.
    destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM x u Hxcore Hu)
      as [y [Hycore Hxy]]. exists y. split; [|exact Hxy]. apply (proj2 (Hq y)).
    apply (hcs_adjoin_subset M classic HM x u y b Hxy).
    - intros v Hv. apply (proj2 (Hab v)). left. exact (proj1 (Hp x) Hxp v Hv).
    - apply (proj2 (Hab u)). right. now apply hs_model_reflexive. }
  destruct (hcs_image_core_exists M classic HM f p q p Hqcore Hfunc) as [r [Hrcore Himage]].
  pose proof (hcs_finite_image M classic rank_laws trichotomy_laws HM f p q r
    Hpcore Hqcore Hfinite Hfunc Himage) as Hrfinite.
  apply (hcs_finite_union M classic rank_laws trichotomy_laws HM p r q Hpcore Hrcore Hfinite Hrfinite).
  exact (hcs_pow_adjoin_union M classic rank_laws trichotomy_laws HM a u b p q f r
    Hqcore Hpcore Hp Hq Hab Hmap Himage).
Qed.

Theorem hcs_finite_pow_empty M (classic : h_classical) : hs_model M -> forall e p,
  hss_empty M e -> hss_pow M e p -> hcs_finite M p.
Proof.
  intros HM e p He Hp. apply (hcs_finite_adjoin M HM e e p (hcs_finite_empty M e He)).
  intro z. split.
  - intro Hzp. right. apply (proj2 (hs_model_extensionality M classic HM z e)).
    intro w. split; [exact (proj1 (Hp z) Hzp w)|]. intro Hw. exfalso. exact (He w Hw).
  - intros [Hze|Eze]; [exfalso; exact (He z Hze)|].
    apply (proj2 (Hp z)). intros w Hw.
    apply (proj1 (hs_model_membership_congruent M classic HM w w z e (hs_model_reflexive M HM w) Eze)). exact Hw.
Qed.

Definition hcs_finite_pow_property :=
  Ex (And (h_pow_formula (Var 1) (Var 0)) (hcs_finite_formula (Var 0))).
Theorem hcs_finite_pow_property_language : formula_wf TH hcs_finite_pow_property = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_pow_property_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_pow_property <->
  exists p, hss_pow M (rho 0) p /\ hcs_finite M p.
Proof.
  unfold hcs_finite_pow_property. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hss_pow_formula_denote M classic).
  setoid_rewrite (hcs_finite_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_finite_pow M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a p,
  hss_rank_core M a -> hcs_finite M a -> hss_pow M a p -> hcs_finite M p.
Proof.
  intros HM a p Ha Hfinite Hp.
  assert (Hproperty : hs_formula_denote M (hs_extend M a (fun _ => a)) hcs_finite_pow_property).
  { apply (hcs_finite_formula_induction M classic rank_laws HM a hcs_finite_pow_property
      (fun _ => a) Ha Hfinite hcs_finite_pow_property_language).
    - intros e He. assert (Hecore : hss_rank_core M e).
      { apply (hss_rank_core_subset_closed M classic HM e a Ha). intros z Hz. exfalso. exact (He z Hz). }
      destruct (hss_rank_core_pow_total M classic rank_laws HM e Hecore) as [q [Hq Hqcore]].
      apply (proj2 (hcs_finite_pow_property_denote M classic _)). cbn [hs_extend].
      exists q. split; [exact Hq|exact (hcs_finite_pow_empty M classic HM e q He Hq)].
    - intros x u y Hxa Hua Hxy Hpx.
      apply (hcs_finite_pow_property_denote M classic _) in Hpx as [q [Hq Hqfinite]]. cbn [hs_extend] in Hq.
      pose proof (hss_rank_core_subset_closed M classic HM x a Ha Hxa) as Hxcore.
      pose proof (hss_rank_core_transitive M rank_laws HM u a Ha Hua) as Hucore.
      pose proof (hss_rank_core_subset_closed M classic HM y a Ha
        (hcs_adjoin_subset M classic HM x u y a Hxy Hxa Hua)) as Hycore.
      destruct (hss_rank_core_pow_total M classic rank_laws HM y Hycore) as [r [Hr Hrcore]].
      apply (proj2 (hcs_finite_pow_property_denote M classic _)). cbn [hs_extend].
      exists r. split; [exact Hr|].
      exact (hcs_finite_pow_adjoin M classic rank_laws trichotomy_laws HM x u y q r
        Hxcore Hucore Hycore Hq Hr Hxy Hqfinite). }
  apply (hcs_finite_pow_property_denote M classic _) in Hproperty as [q [Hq Hqfinite]]. cbn [hs_extend] in Hq.
  apply (hcs_finite_proper M classic HM q p); [|exact Hqfinite].
  exact (hss_pow_unique M classic HM a q p Hq Hp).
Qed.

Print Assumptions hcs_adjoin_map_member_denote.
Print Assumptions hcs_adjoin_map_core_exists.
Print Assumptions hcs_adjoin_map_function.
Print Assumptions hcs_finite_pow_adjoin.
Print Assumptions hcs_finite_pow.
