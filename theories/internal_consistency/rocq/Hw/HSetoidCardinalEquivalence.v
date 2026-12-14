(** Equinumerosity on all rank-core sets is an equivalence relation.
    Inverses and composites are actual sets constructed by H Separation with
    the formulas displayed here; no choice of representatives is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_inverse_member_template :=
  Ex (Ex (And (hcs_edge_formula (Var 3) (Var 1) (Var 0))
    (h_opair_formula (Var 0) (Var 1) (Var 2)))).
Definition hcs_inverse M f g := forall t, hs_membership M t g <->
  exists x y, hcs_edge M f x y /\ hcs_opair M y x t.

Theorem hcs_inverse_member_language : formula_wf TH hcs_inverse_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_inverse_member_scoped : scoped 2 hcs_inverse_member_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_inverse_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_inverse_member_template <->
  exists x y, hcs_edge M (rho 1) x y /\ hcs_opair M y x (rho 0).
Proof. unfold hcs_inverse_member_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_inverse_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_function M f a b ->
  exists g, hss_rank_core M g /\ hcs_inverse M f g.
Proof.
  intros HM f a b Ha Hb Hf.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM b a Hb Ha)
    as [p [Hp Hproduct]].
  destruct (hss_rank_core_comprehension M classic HM p (fun _ => f)
    hcs_inverse_member_template Hp hcs_inverse_member_language) as [g [Hg Hspec]].
  exists g. split; [exact Hg|]. intro t. rewrite Hspec, (hcs_inverse_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intros H. split; [|exact H].
  destruct H as [x [y [Hxy Hyx]]].
  destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
  apply (proj2 (Hproduct t)). exists y. split; [exact Hy|]. exists x. auto.
Qed.

Theorem hcs_inverse_edge M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f g a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_function M f a b -> hcs_inverse M f g ->
  forall x y, hcs_edge M g y x <-> hcs_edge M f x y.
Proof.
  intros HM f g a b Ha Hb Hf Hinverse x y. split.
  - intros [t [Ht Hyx]]. apply Hinverse in Ht as [u [v [Huv Hvu]]].
    destruct (hcs_opair_injective M classic HM v u y x t Hvu Hyx) as [Ey Ex].
    exact (hcs_edge_transport M classic HM f u x v y Ex Ey Huv).
  - intro Hxy. destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
    pose proof (hss_rank_core_transitive M rank_laws HM x a Ha Hx) as Hxcore.
    pose proof (hss_rank_core_transitive M rank_laws HM y b Hb Hy) as Hycore.
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM y x Hycore Hxcore)
      as [t [Htcore Hyx]]. exists t. split; [|exact Hyx].
    apply (proj2 (Hinverse t)). exists x,y. auto.
Qed.

Theorem hcs_inverse_bijection M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f g a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_bijection M f a b -> hcs_inverse M f g ->
  hcs_bijection M g b a.
Proof.
  intros HM f g a b Ha Hb Hbij Hinv.
  pose proof (hcb_function M f a b Hbij) as Hf.
  pose proof (hcs_inverse_edge M classic rank_laws trichotomy_laws HM f g a b Ha Hb Hf Hinv) as E.
  constructor.
  - constructor.
    + intros t Ht. apply Hinv in Ht as [x [y [Hxy Hyx]]].
      destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
      exists y,x. auto.
    + intros y Hy. destruct (hcb_surjective M f a b Hbij y Hy) as [x [Hx Hxy]].
      exists x. split; [exact Hx|]. now apply (proj2 (E x y)).
    + intros y x z Hx Hz. apply (hcb_injective M f a b Hbij x z y).
      * now apply (proj1 (E x y)).
      * now apply (proj1 (E z y)).
  - intros x y z Hx Hy. apply (hcf_functional M f a b Hf z x y).
    + now apply (proj1 (E z x)).
    + now apply (proj1 (E z y)).
  - intros x Hx. destruct (hcf_total M f a b Hf x Hx) as [y [Hy Hxy]].
    exists y. split; [exact Hy|]. now apply (proj2 (E x y)).
Qed.

Theorem hcs_equinumerous_symmetric M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_equinumerous M a b -> hcs_equinumerous M b a.
Proof.
  intros HM a b Ha Hb [f Hbij].
  destruct (hcs_inverse_core_exists M classic rank_laws trichotomy_laws HM f a b Ha Hb
    (hcb_function M f a b Hbij)) as [g [Hg Hinv]]. exists g.
  exact (hcs_inverse_bijection M classic rank_laws trichotomy_laws HM f g a b Ha Hb Hbij Hinv).
Qed.

Definition hcs_composite_member_template :=
  Ex (Ex (Ex (And (hcs_edge_formula (Var 4) (Var 2) (Var 1))
    (And (hcs_edge_formula (Var 5) (Var 1) (Var 0))
      (h_opair_formula (Var 2) (Var 0) (Var 3)))))).
Definition hcs_composite M f g h := forall t, hs_membership M t h <->
  exists x y z, hcs_edge M f x y /\ hcs_edge M g y z /\ hcs_opair M x z t.

Theorem hcs_composite_member_language : formula_wf TH hcs_composite_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_composite_member_scoped : scoped 3 hcs_composite_member_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_composite_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_composite_member_template <->
  exists x y z, hcs_edge M (rho 1) x y /\ hcs_edge M (rho 2) y z /\ hcs_opair M x z (rho 0).
Proof. unfold hcs_composite_member_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_composite_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f g a b c,
  hss_rank_core M a -> hss_rank_core M c -> hcs_function M f a b -> hcs_function M g b c ->
  exists h, hss_rank_core M h /\ hcs_composite M f g h.
Proof.
  intros HM f g a b c Ha Hc Hf Hg.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a c Ha Hc)
    as [p [Hp Hproduct]].
  destruct (hss_rank_core_comprehension M classic HM p
    (fun n => match n with 0 => f | _ => g end)
    hcs_composite_member_template Hp hcs_composite_member_language) as [h [Hh Hspec]].
  exists h. split; [exact Hh|]. intro t. rewrite Hspec, (hcs_composite_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intros H. split; [|exact H].
  destruct H as [x [y [z [Hxy [Hyz Hxz]]]]].
  destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
  destruct (hcs_function_edge_types M classic HM g b c y z Hg Hyz) as [Hy' Hz].
  apply (proj2 (Hproduct t)). exists x. split; [exact Hx|]. exists z. auto.
Qed.

Theorem hcs_composite_edge M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f g h a b c,
  hss_rank_core M a -> hss_rank_core M c -> hcs_function M f a b -> hcs_function M g b c ->
  hcs_composite M f g h -> forall x z,
  hcs_edge M h x z <-> exists y, hcs_edge M f x y /\ hcs_edge M g y z.
Proof.
  intros HM f g h a b c Ha Hc Hf Hg Hcomp x z. split.
  - intros [t [Ht Hxz]]. apply Hcomp in Ht as [u [v [w [Huv [Hvw Huw]]]]].
    destruct (hcs_opair_injective M classic HM u w x z t Huw Hxz) as [Ex Ez].
    exists v. split.
    + exact (hcs_edge_transport M classic HM f u x v v Ex (hs_model_reflexive M HM v) Huv).
    + exact (hcs_edge_transport M classic HM g v v w z (hs_model_reflexive M HM v) Ez Hvw).
  - intros [y [Hxy Hyz]].
    destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
    destruct (hcs_function_edge_types M classic HM g b c y z Hg Hyz) as [Hy' Hz].
    pose proof (hss_rank_core_transitive M rank_laws HM x a Ha Hx) as Hxcore.
    pose proof (hss_rank_core_transitive M rank_laws HM z c Hc Hz) as Hzcore.
    destruct (hcs_opair_core_exists M classic rank_laws trichotomy_laws HM x z Hxcore Hzcore)
      as [t [Htcore Hxz]]. exists t. split; [|exact Hxz].
    apply (proj2 (Hcomp t)). exists x,y,z. auto.
Qed.

Theorem hcs_composite_bijection M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f g h a b c,
  hss_rank_core M a -> hss_rank_core M c -> hcs_bijection M f a b -> hcs_bijection M g b c ->
  hcs_composite M f g h -> hcs_bijection M h a c.
Proof.
  intros HM f g h a b c Ha Hc Hfb Hgb Hcomp.
  pose proof (hcb_function M f a b Hfb) as Hf.
  pose proof (hcb_function M g b c Hgb) as Hg.
  pose proof (hcs_composite_edge M classic rank_laws trichotomy_laws HM f g h a b c
    Ha Hc Hf Hg Hcomp) as E.
  constructor.
  - constructor.
    + intros t Ht. apply Hcomp in Ht as [x [y [z [Hxy [Hyz Hxz]]]]].
      destruct (hcs_function_edge_types M classic HM f a b x y Hf Hxy) as [Hx Hy].
      destruct (hcs_function_edge_types M classic HM g b c y z Hg Hyz) as [Hy' Hz].
      exists x,z. auto.
    + intros x Hx. destruct (hcf_total M f a b Hf x Hx) as [y [Hy Hxy]].
      destruct (hcf_total M g b c Hg y Hy) as [z [Hz Hyz]].
      exists z. split; [exact Hz|]. apply (proj2 (E x z)). exists y. auto.
    + intros x y z Hy Hz. apply E in Hy as [u [Hxu Huy]]. apply E in Hz as [v [Hxv Hvz]].
      pose proof (hcf_functional M f a b Hf x u v Hxu Hxv) as Euv.
      apply (hcf_functional M g b c Hg v y z); [|exact Hvz].
      exact (hcs_edge_transport M classic HM g u v y y Euv (hs_model_reflexive M HM y) Huy).
  - intros x y z Hx Hy. apply E in Hx as [u [Hxu Huz]]. apply E in Hy as [v [Hyv Hvz]].
    pose proof (hcb_injective M g b c Hgb u v z Huz Hvz) as Euv.
    apply (hcb_injective M f a b Hfb x y v); [|exact Hyv].
    exact (hcs_edge_transport M classic HM f x x u v (hs_model_reflexive M HM x) Euv Hxu).
  - intros z Hz. destruct (hcb_surjective M g b c Hgb z Hz) as [y [Hy Hyz]].
    destruct (hcb_surjective M f a b Hfb y Hy) as [x [Hx Hxy]].
    exists x. split; [exact Hx|]. apply (proj2 (E x z)). exists y. auto.
Qed.

Theorem hcs_equinumerous_transitive M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b c,
  hss_rank_core M a -> hss_rank_core M c ->
  hcs_equinumerous M a b -> hcs_equinumerous M b c -> hcs_equinumerous M a c.
Proof.
  intros HM a b c Ha Hc [f Hf] [g Hg].
  destruct (hcs_composite_core_exists M classic rank_laws trichotomy_laws HM f g a b c
    Ha Hc (hcb_function M f a b Hf) (hcb_function M g b c Hg)) as [h [Hh Hcomp]]. exists h.
  exact (hcs_composite_bijection M classic rank_laws trichotomy_laws HM f g h a b c
    Ha Hc Hf Hg Hcomp).
Qed.

Print Assumptions hcs_inverse_member_denote.
Print Assumptions hcs_inverse_core_exists.
Print Assumptions hcs_equinumerous_symmetric.
Print Assumptions hcs_composite_member_denote.
Print Assumptions hcs_composite_core_exists.
Print Assumptions hcs_equinumerous_transitive.
