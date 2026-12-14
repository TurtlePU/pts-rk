(** Bijections induce bijections of Cartesian products and full powersets.
    All induced maps use first-order graph templates. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts
  HSetoidRankCore HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFiniteImages HSetoidFinitePowerset
  HSetoidDefinableGraphs HSetoidCardinalOperations HSetoidCardinalBijections.
Unset Implicit Arguments.

Theorem hcs_opair_congruence M (classic : h_classical) : hs_model M -> forall a b c d p q,
  hs_equality M a c -> hs_equality M b d -> hcs_opair M a b p -> hcs_opair M c d q ->
  hs_equality M p q.
Proof.
  intros HM a b c d p q Ea Eb Hp Hq. apply (hcs_opair_unique M classic HM c d p q); [|exact Hq].
  exact (hcs_opair_transport M classic HM a c b d p p Ea Eb (hs_model_reflexive M HM p) Hp).
Qed.

Definition hcs_product_map_template :=
  Ex (Ex (Ex (Ex
    (And (h_opair_formula (Var 3) (Var 2) (Var 4))
      (And (h_opair_formula (Var 1) (Var 0) (Var 5))
        (And (hcs_edge_formula (Var 6) (Var 3) (Var 1))
          (hcs_edge_formula (Var 7) (Var 2) (Var 0)))))))).
Theorem hcs_product_map_language : formula_wf TH hcs_product_map_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_product_map_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_product_map_template <->
  exists a b c d, hcs_opair M a b (rho 0) /\ hcs_opair M c d (rho 1) /\
    hcs_edge M (rho 2) a c /\ hcs_edge M (rho 3) b d.
Proof. unfold hcs_product_map_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_product_equinumerous M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c d p q,
  hss_rank_core M a -> hss_rank_core M b -> hss_rank_core M c -> hss_rank_core M d ->
  hcs_product M a b p -> hcs_product M c d q ->
  hcs_equinumerous M a c -> hcs_equinumerous M b d -> hcs_equinumerous M p q.
Proof.
  intros HM a b c d p q Ha Hb Hc Hd Hp Hq [f Hfbij] [g Hgbij].
  pose proof (hcb_function M f a c Hfbij) as Hf.
  pose proof (hcb_function M g b d Hgbij) as Hg.
  pose proof (hcs_product_core M classic rank_laws trichotomy_laws HM a b p Ha Hb Hp) as Hpcore.
  pose proof (hcs_product_core M classic rank_laws trichotomy_laws HM c d q Hc Hd Hq) as Hqcore.
  set (rho := fun n => match n with 0 => f | _ => g end).
  assert (E : forall x y, hcs_relation_denote M rho hcs_product_map_template x y <->
    exists v w v' w', hcs_opair M v w x /\ hcs_opair M v' w' y /\ hcs_edge M f v v' /\ hcs_edge M g w w').
  { intros x y. unfold hcs_relation_denote. rewrite (hcs_product_map_denote M classic). reflexivity. }
  apply (hcs_definable_bijection M classic rank_laws trichotomy_laws HM rho
    hcs_product_map_template p q hcs_product_map_language Hpcore Hqcore).
  - intros x Hxp. destruct (proj1 (Hp x) Hxp) as [v [Hv [w [Hw Hop]]]].
    destruct (hcf_total M f a c Hf v Hv) as [v' [Hv' Hvv']].
    destruct (hcf_total M g b d Hg w Hw) as [w' [Hw' Hww']].
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM v' w'
      (hss_rank_core_transitive M rank_laws HM v' c Hc Hv')
      (hss_rank_core_transitive M rank_laws HM w' d Hd Hw')) as [y [Hycore Hop']].
    exists y. split.
    + apply (proj2 (Hq y)). exists v'. split; [exact Hv'|]. exists w'. auto.
    + apply (proj2 (E x y)). exists v,w,v',w'. auto.
  - intros x y z Hxp Hyq Hzq Rxy Rxz.
    apply E in Rxy as [v [w [v' [w' [Hop [Hop' [Hvv' Hww']]]]]]].
    apply E in Rxz as [u [t [u' [t' [Hut [Hut' [Huu' Htt']]]]]]].
    destruct (hcs_opair_injective M classic HM v w u t x Hop Hut) as [Evu Ewt].
    apply (hcs_opair_congruence M classic HM v' w' u' t' y z); [| |exact Hop'|exact Hut'].
    + apply (hcf_functional M f a c Hf u v' u'); [|exact Huu'].
      exact (hcs_edge_transport M classic HM f v u v' v' Evu (hs_model_reflexive M HM v') Hvv').
    + apply (hcf_functional M g b d Hg t w' t'); [|exact Htt'].
      exact (hcs_edge_transport M classic HM g w t w' w' Ewt (hs_model_reflexive M HM w') Hww').
  - intros x y z Hxp Hyp Hzq Rxz Ryz.
    apply E in Rxz as [v [w [v' [w' [Hop [Hop' [Hvv' Hww']]]]]]].
    apply E in Ryz as [u [t [u' [t' [Hut [Hut' [Huu' Htt']]]]]]].
    destruct (hcs_opair_injective M classic HM v' w' u' t' z Hop' Hut') as [Evu Ewt].
    apply (hcs_opair_congruence M classic HM v w u t x y); [| |exact Hop|exact Hut].
    + apply (hcb_injective M f a c Hfbij v u u'); [|exact Huu'].
      exact (hcs_edge_transport M classic HM f v v v' u' (hs_model_reflexive M HM v) Evu Hvv').
    + apply (hcb_injective M g b d Hgbij w t t'); [|exact Htt'].
      exact (hcs_edge_transport M classic HM g w w w' t' (hs_model_reflexive M HM w) Ewt Hww').
  - intros y Hyq. destruct (proj1 (Hq y) Hyq) as [v' [Hv' [w' [Hw' Hop']]]].
    destruct (hcb_surjective M f a c Hfbij v' Hv') as [v [Hv Hvv']].
    destruct (hcb_surjective M g b d Hgbij w' Hw') as [w [Hw Hww']].
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM v w
      (hss_rank_core_transitive M rank_laws HM v a Ha Hv)
      (hss_rank_core_transitive M rank_laws HM w b Hb Hw)) as [x [Hxcore Hop]].
    exists x. split.
    + apply (proj2 (Hp x)). exists v. split; [exact Hv|]. exists w. auto.
    + apply (proj2 (E x y)). exists v,w,v',w'. auto.
Qed.

Definition hcs_preimage_member_template :=
  Ex (And (mem (Var 0) (Var 3)) (hcs_edge_formula (Var 2) (Var 1) (Var 0))).
Theorem hcs_preimage_member_language : formula_wf TH hcs_preimage_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_preimage_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_preimage_member_template <->
  exists y, hs_membership M y (rho 2) /\ hcs_edge M (rho 1) (rho 0) y.
Proof. unfold hcs_preimage_member_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_bijection_preimage M (classic : h_classical) : hs_model M -> forall f a b y,
  hss_rank_core M a -> hcs_bijection M f a b -> hss_subset M y b ->
  exists x, hss_subset M x a /\ hcs_image M f x y.
Proof.
  intros HM f a b y Ha Hbij Hyb. pose proof (hcb_function M f a b Hbij) as Hf.
  destruct (hss_rank_core_comprehension M classic HM a
    (fun n => match n with 0 => f | _ => y end)
    hcs_preimage_member_template Ha hcs_preimage_member_language) as [x [Hxcore Hsep]].
  assert (Hspec : forall u, hs_membership M u x <-> hs_membership M u a /\
    exists v, hs_membership M v y /\ hcs_edge M f u v).
  { intro u. rewrite Hsep, (hcs_preimage_member_denote M classic). reflexivity. }
  exists x. split; [intros u Hu; exact (proj1 (proj1 (Hspec u) Hu))|].
  intro v. split.
  - intro Hvy. destruct (hcb_surjective M f a b Hbij v (Hyb v Hvy)) as [u [Hua Huv]].
    exists u. split; [|exact Huv]. apply (proj2 (Hspec u)). split; [exact Hua|]. exists v. auto.
  - intros [u [Hux Huv]]. destruct (proj1 (Hspec u) Hux) as [Hua [w [Hwy Huw]]].
    pose proof (hcf_functional M f a b Hf u v w Huv Huw) as Evw.
    apply (proj2 (hs_model_membership_congruent M classic HM v w y y Evw (hs_model_reflexive M HM y))). exact Hwy.
Qed.

Theorem hcs_bijection_image_injective M (classic : h_classical) : hs_model M -> forall f a b x y z,
  hcs_bijection M f a b -> hss_subset M x a -> hss_subset M y a ->
  hcs_image M f x z -> hcs_image M f y z -> hs_equality M x y.
Proof.
  intros HM f a b x y z Hbij Hxa Hya Hxz Hyz.
  pose proof (hcb_function M f a b Hbij) as Hf.
  apply (proj2 (hs_model_extensionality M classic HM x y)). intro u. split.
  - intro Hux. destruct (hcf_total M f a b Hf u (Hxa u Hux)) as [v [Hvb Huv]].
    assert (Hvz : hs_membership M v z) by (apply (proj2 (Hxz v)); exists u; auto).
    destruct (proj1 (Hyz v) Hvz) as [w [Hwy Hwv]].
    pose proof (hcb_injective M f a b Hbij u w v Huv Hwv) as Euw.
    apply (proj2 (hs_model_membership_congruent M classic HM u w y y Euw (hs_model_reflexive M HM y))). exact Hwy.
  - intro Huy. destruct (hcf_total M f a b Hf u (Hya u Huy)) as [v [Hvb Huv]].
    assert (Hvz : hs_membership M v z) by (apply (proj2 (Hyz v)); exists u; auto).
    destruct (proj1 (Hxz v) Hvz) as [w [Hwx Hwv]].
    pose proof (hcb_injective M f a b Hbij u w v Huv Hwv) as Euw.
    apply (proj2 (hs_model_membership_congruent M classic HM u w x x Euw (hs_model_reflexive M HM x))). exact Hwx.
Qed.

Theorem hcs_pow_equinumerous M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b p q,
  hss_rank_core M a -> hss_rank_core M b -> hss_pow M a p -> hss_pow M b q ->
  hcs_equinumerous M a b -> hcs_equinumerous M p q.
Proof.
  intros HM a b p q Ha Hb Hp Hq [f Hbij].
  pose proof (hcb_function M f a b Hbij) as Hf.
  pose proof (hcs_pow_core M classic rank_laws HM a p Ha Hp) as Hpcore.
  pose proof (hcs_pow_core M classic rank_laws HM b q Hb Hq) as Hqcore.
  set (relation := hcs_image_formula (Var 2) (Var 0) (Var 1)).
  assert (Hlanguage : formula_wf TH relation = true) by (vm_compute; reflexivity).
  assert (E : forall x y, hcs_relation_denote M (fun _ => f) relation x y <-> hcs_image M f x y).
  { intros x y. unfold hcs_relation_denote,relation. rewrite (hcs_image_formula_denote M classic). reflexivity. }
  apply (hcs_definable_bijection M classic rank_laws trichotomy_laws HM (fun _ => f)
    relation p q Hlanguage Hpcore Hqcore).
  - intros x Hxp. destruct (hcs_image_core_exists M classic HM f a b x Hb Hf) as [y [Hycore Himage]].
    exists y. split; [|now apply (proj2 (E x y))]. apply (proj2 (Hq y)).
    intros v Hvy. destruct (proj1 (Himage v) Hvy) as [u [Hux Huv]].
    exact (proj2 (hcs_function_edge_types M classic HM f a b u v Hf Huv)).
  - intros x y z Hxp Hyq Hzq Rxy Rxz. apply E in Rxy. apply E in Rxz.
    exact (hcs_image_unique M classic HM f x y z Rxy Rxz).
  - intros x y z Hxp Hyp Hzq Rxz Ryz. apply E in Rxz. apply E in Ryz.
    exact (hcs_bijection_image_injective M classic HM f a b x y z Hbij
      (proj1 (Hp x) Hxp) (proj1 (Hp y) Hyp) Rxz Ryz).
  - intros y Hyq. destruct (hcs_bijection_preimage M classic HM f a b y Ha Hbij (proj1 (Hq y) Hyq))
      as [x [Hxa Himage]]. exists x. split; [now apply (proj2 (Hp x))|now apply (proj2 (E x y))].
Qed.

Print Assumptions hcs_product_map_denote.
Print Assumptions hcs_product_equinumerous.
Print Assumptions hcs_bijection_preimage.
Print Assumptions hcs_bijection_image_injective.
Print Assumptions hcs_pow_equinumerous.
