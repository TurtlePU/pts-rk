(** Structural bijection lemmas for the exact cardinal operation relations. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset
  HSetoidDefinableGraphs HSetoidCardinalOperations.
Unset Implicit Arguments.

Theorem hcs_opair_unique M (classic : h_classical) : hs_model M -> forall a b p q,
  hcs_opair M a b p -> hcs_opair M a b q -> hs_equality M p q.
Proof.
  intros HM a b p q [s [t [[Hs Ht] Hst]]] [u [v [[Hu Hv] Huv]]].
  pose proof (hcs_pair_unique M classic HM a a s u Hs Hu) as Esu.
  pose proof (hcs_pair_unique M classic HM a b t v Ht Hv) as Etv.
  apply (hcs_pair_unique M classic HM u v p q); [|exact Huv].
  exact (hcs_pair_transport M classic HM s u t v p p Esu Etv (hs_model_reflexive M HM p) Hst).
Qed.

Theorem hcs_equinumerous_set_proper M (classic : h_classical) : hs_model M -> forall a a' b b',
  hs_equality M a a' -> hs_equality M b b' ->
  (hcs_equinumerous M a b <-> hcs_equinumerous M a' b').
Proof.
  intros HM a a' b b' Ea Eb.
  assert (E : forall n, hs_equality M (match n with 0 => a | _ => b end)
    (match n with 0 => a' | _ => b' end)).
  { intros [|n]; assumption. }
  pose proof (hs_formula_denote_proper M classic HM
    (fun n => match n with 0 => a | _ => b end)
    (fun n => match n with 0 => a' | _ => b' end) hcs_equinumerous_template E) as H.
  rewrite !(hcs_equinumerous_template_denote M classic) in H. exact H.
Qed.

Theorem hcs_equinumerous_of_equal M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hs_equality M a b -> hcs_equinumerous M a b.
Proof.
  intros HM a b Ha Eab.
  apply (proj1 (hcs_equinumerous_set_proper M classic HM a a a b (hs_model_reflexive M HM a) Eab)).
  exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM a Ha).
Qed.

Theorem hcs_adjoin_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a u s,
  hss_rank_core M a -> hss_rank_core M u -> hcs_adjoin M a u s -> hss_rank_core M s.
Proof.
  intros HM a u s Ha Hu Hs.
  destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM a u Ha Hu)
    as [t [Ht Hspec]]. apply (hss_rank_core_subset_closed M classic HM s t Ht).
  intros z Hz. apply (proj2 (Hspec z)), (proj1 (Hs z)), Hz.
Qed.
Theorem hcs_product_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b p,
  hss_rank_core M a -> hss_rank_core M b -> hcs_product M a b p -> hss_rank_core M p.
Proof.
  intros HM a b p Ha Hb Hp.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [q [Hq Hspec]]. apply (hss_rank_core_subset_closed M classic HM p q Hq).
  intros z Hz. apply (proj2 (Hspec z)), (proj1 (Hp z)), Hz.
Qed.
Theorem hcs_coproduct_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a b p,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> hss_rank_core M a -> hss_rank_core M b ->
  hcs_coproduct M tag0 tag1 a b p -> hss_rank_core M p.
Proof.
  intros HM tag0 tag1 a b p Ht0 Ht1 Ha Hb Hp.
  destruct (hcs_coproduct_core_exists M classic rank_laws trichotomy_laws HM tag0 tag1 a b Ht0 Ht1 Ha Hb)
    as [q [Hq Hspec]]. apply (hss_rank_core_subset_closed M classic HM p q Hq).
  intros z Hz. apply (proj2 (Hspec z)), (proj1 (Hp z)), Hz.
Qed.

Definition hcs_fresh_adjoin_map_template :=
  Or (hcs_edge_formula (Var 2) (Var 0) (Var 1))
    (And (Eq (Var 0) (Var 3)) (Eq (Var 1) (Var 4))).
Theorem hcs_fresh_adjoin_map_language : formula_wf TH hcs_fresh_adjoin_map_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_fresh_adjoin_map_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_fresh_adjoin_map_template <->
  hcs_edge M (rho 2) (rho 0) (rho 1) \/
    (hs_equality M (rho 0) (rho 3) /\ hs_equality M (rho 1) (rho 4)).
Proof.
  unfold hcs_fresh_adjoin_map_template. rewrite (hss_denote_or M classic).
  rewrite (hss_denote_and M classic), (hcs_edge_formula_denote M classic).
  reflexivity.
Qed.

Theorem hcs_fresh_adjoin_equinumerous M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b u v s t,
  hss_rank_core M s -> hss_rank_core M t ->
  ~ hs_membership M u a -> ~ hs_membership M v b ->
  hcs_adjoin M a u s -> hcs_adjoin M b v t -> hcs_equinumerous M a b -> hcs_equinumerous M s t.
Proof.
  intros HM a b u v s t Hs Ht Hua Hvb HjoinA HjoinB [f Hbij].
  pose proof (hcb_function M f a b Hbij) as Hf.
  set (rho := fun n => match n with 0 => f | 1 => u | _ => v end).
  assert (E : forall x y, hcs_relation_denote M rho hcs_fresh_adjoin_map_template x y <->
    hcs_edge M f x y \/ (hs_equality M x u /\ hs_equality M y v)).
  { intros x y. unfold hcs_relation_denote. rewrite (hcs_fresh_adjoin_map_denote M classic). reflexivity. }
  apply (hcs_definable_bijection M classic rank_laws trichotomy_laws HM rho
    hcs_fresh_adjoin_map_template s t hcs_fresh_adjoin_map_language Hs Ht).
  - intros x Hx. destruct (proj1 (HjoinA x) Hx) as [Hxa|Exu].
    + destruct (hcf_total M f a b Hf x Hxa) as [y [Hy Hxy]]. exists y. split.
      * apply (proj2 (HjoinB y)). now left.
      * apply (proj2 (E x y)). now left.
    + exists v. split.
      * apply (proj2 (HjoinB v)). right. now apply hs_model_reflexive.
      * apply (proj2 (E x v)). right. split; [exact Exu|now apply hs_model_reflexive].
  - intros x y z Hx Hy Hz Rxy Rxz. apply E in Rxy. apply E in Rxz.
    destruct Rxy as [Hxy|[Exu Eyv]]; destruct Rxz as [Hxz|[Exu' Ezv]].
    + exact (hcf_functional M f a b Hf x y z Hxy Hxz).
    + exfalso. apply Hua. apply (proj1 (hs_model_membership_congruent M classic HM x u a a Exu' (hs_model_reflexive M HM a))).
      exact (proj1 (hcs_function_edge_types M classic HM f a b x y Hf Hxy)).
    + exfalso. apply Hua. apply (proj1 (hs_model_membership_congruent M classic HM x u a a Exu (hs_model_reflexive M HM a))).
      exact (proj1 (hcs_function_edge_types M classic HM f a b x z Hf Hxz)).
    + apply (hs_model_transitive M HM y v z Eyv). now apply hs_model_symmetric.
  - intros x y z Hx Hy Hz Rxz Ryz. apply E in Rxz. apply E in Ryz.
    destruct Rxz as [Hxz|[Exu Ezv]]; destruct Ryz as [Hyz|[Eyu Ezv']].
    + exact (hcb_injective M f a b Hbij x y z Hxz Hyz).
    + exfalso. apply Hvb. apply (proj1 (hs_model_membership_congruent M classic HM z v b b Ezv' (hs_model_reflexive M HM b))).
      exact (proj2 (hcs_function_edge_types M classic HM f a b x z Hf Hxz)).
    + exfalso. apply Hvb. apply (proj1 (hs_model_membership_congruent M classic HM z v b b Ezv (hs_model_reflexive M HM b))).
      exact (proj2 (hcs_function_edge_types M classic HM f a b y z Hf Hyz)).
    + apply (hs_model_transitive M HM x u y Exu). now apply hs_model_symmetric.
  - intros y Hy. destruct (proj1 (HjoinB y) Hy) as [Hyb|Eyv].
    + destruct (hcb_surjective M f a b Hbij y Hyb) as [x [Hx Hxy]]. exists x. split.
      * apply (proj2 (HjoinA x)). now left.
      * apply (proj2 (E x y)). now left.
    + exists u. split.
      * apply (proj2 (HjoinA u)). right. now apply hs_model_reflexive.
      * apply (proj2 (E u y)). right. split; [now apply hs_model_reflexive|exact Eyv].
Qed.

Print Assumptions hcs_opair_unique.
Print Assumptions hcs_equinumerous_set_proper.
Print Assumptions hcs_fresh_adjoin_map_denote.
Print Assumptions hcs_fresh_adjoin_equinumerous.
