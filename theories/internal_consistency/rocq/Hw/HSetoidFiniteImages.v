(** Images of internally finite core sets are internally finite. The image
    operation and the induction predicate below are concrete H formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCardinalSets HSetoidCardinalRelations HSetoidFiniteSets.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_image M f a b := forall y, hs_membership M y b <->
  exists x, hs_membership M x a /\ hcs_edge M f x y.
Definition hcs_image_template :=
  All (Iff (mem (Var 0) (Var 3))
    (Ex (And (mem (Var 0) (Var 3)) (hcs_edge_formula (Var 2) (Var 0) (Var 1))))).
Definition hcs_image_formula f a b := h_instance hcs_image_template [f; a; b].

Theorem hcs_image_template_language : formula_wf TH hcs_image_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_image_template_scoped : scoped 3 hcs_image_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_image_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_image_template <-> hcs_image M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_image_template, hcs_image. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). hcs_semantics M classic. reflexivity.
Qed.
Theorem hcs_image_formula_denote M (classic : h_classical) rho f a b :
  hs_formula_denote M rho (hcs_image_formula f a b) <->
  hcs_image M (hs_term_denote M rho f) (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hcs_image_formula. rewrite hss_instance_denote, (hcs_image_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Definition hcs_image_member_template :=
  Ex (And (mem (Var 0) (Var 2)) (hcs_edge_formula (Var 3) (Var 0) (Var 1))).
Theorem hcs_image_member_language : formula_wf TH hcs_image_member_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_image_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_image_member_template <->
  exists x, hs_membership M x (rho 1) /\ hcs_edge M (rho 2) x (rho 0).
Proof. unfold hcs_image_member_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_image_core_exists M (classic : h_classical) : hs_model M -> forall f a b x,
  hss_rank_core M b -> hcs_function M f a b ->
  exists y, hss_rank_core M y /\ hcs_image M f x y.
Proof.
  intros HM f a b x Hb Hf.
  destruct (hss_rank_core_comprehension M classic HM b
    (fun n => match n with 0 => x | _ => f end)
    hcs_image_member_template Hb hcs_image_member_language) as [y [Hy Hspec]].
  exists y. split; [exact Hy|]. intro z. rewrite Hspec, (hcs_image_member_denote M classic).
  cbn [hs_extend]. split; [tauto|]. intro H. split; [|exact H].
  destruct H as [u [Hu Huz]]. exact (proj2 (hcs_function_edge_types M classic HM f a b u z Hf Huz)).
Qed.

Theorem hcs_image_unique M (classic : h_classical) : hs_model M -> forall f a b c,
  hcs_image M f a b -> hcs_image M f a c -> hs_equality M b c.
Proof.
  intros HM f a b c Hb Hc. apply (proj2 (hs_model_extensionality M classic HM b c)).
  intro z. specialize (Hb z). specialize (Hc z). tauto.
Qed.

Theorem hcs_image_core M (classic : h_classical) : hs_model M -> forall f a b x y,
  hss_rank_core M b -> hcs_function M f a b -> hcs_image M f x y -> hss_rank_core M y.
Proof.
  intros HM f a b x y Hb Hf Hy. apply (hss_rank_core_subset_closed M classic HM y b Hb).
  intros z Hz. apply Hy in Hz as [u [Hu Huz]].
  exact (proj2 (hcs_function_edge_types M classic HM f a b u z Hf Huz)).
Qed.

Theorem hcs_image_adjoin M (classic : h_classical) : hs_model M -> forall f a b x u x' y v y',
  hcs_function M f a b -> hcs_adjoin M x u x' -> hcs_image M f x y ->
  hcs_edge M f u v -> hcs_adjoin M y v y' -> hcs_image M f x' y'.
Proof.
  intros HM f a b x u x' y v y' Hf Hxx' Himage Huv Hyy' z. split.
  - intro Hz. apply Hyy' in Hz as [Hz|Ezv].
    + apply Himage in Hz as [w [Hw Hwz]]. exists w. split; [apply (proj2 (Hxx' w)); now left|exact Hwz].
    + exists u. split.
      * apply (proj2 (Hxx' u)). right. now apply hs_model_reflexive.
      * apply (hcs_edge_transport M classic HM f u u v z (hs_model_reflexive M HM u));
          [now apply hs_model_symmetric|exact Huv].
  - intros [w [Hw Hwz]]. apply Hxx' in Hw as [Hw|Ewu].
    + apply (proj2 (Hyy' z)). left. apply (proj2 (Himage z)). exists w. auto.
    + apply (proj2 (Hyy' z)). right. apply (hcf_functional M f a b Hf u z v); [|exact Huv].
      exact (hcs_edge_transport M classic HM f w u z z Ewu (hs_model_reflexive M HM z) Hwz).
Qed.

Definition hcs_finite_image_property :=
  Ex (And (hcs_image_formula (Var 2) (Var 1) (Var 0)) (hcs_finite_formula (Var 0))).
Theorem hcs_finite_image_property_language : formula_wf TH hcs_finite_image_property = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_finite_image_property_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_finite_image_property <->
  exists y, hcs_image M (rho 1) (rho 0) y /\ hcs_finite M y.
Proof.
  unfold hcs_finite_image_property. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_image_formula_denote M classic).
  setoid_rewrite (hcs_finite_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_finite_image M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f a b c,
  hss_rank_core M a -> hss_rank_core M b -> hcs_finite M a ->
  hcs_function M f a b -> hcs_image M f a c -> hcs_finite M c.
Proof.
  intros HM f a b c Ha Hb Hfinite Hf Himage.
  assert (Hproperty : hs_formula_denote M (hs_extend M a (fun _ => f)) hcs_finite_image_property).
  { apply (hcs_finite_formula_induction M classic rank_laws HM a hcs_finite_image_property
      (fun _ => f) Ha Hfinite hcs_finite_image_property_language).
    - intros e He. apply (proj2 (hcs_finite_image_property_denote M classic _)). cbn [hs_extend].
      exists e. split; [|apply hcs_finite_empty,He].
      intro z. split; [intro Hz; exfalso; exact (He z Hz)|].
      intros [x [Hx Hxz]]. exfalso. exact (He x Hx).
    - intros x u x' Hxa Hua Hxx' Hpx.
      apply (hcs_finite_image_property_denote M classic _) in Hpx as [y [Hxy Hfy]].
      cbn [hs_extend] in Hxy.
      pose proof (hcs_image_core M classic HM f a b x y Hb Hf Hxy) as Hycore.
      destruct (hcf_total M f a b Hf u Hua) as [v [Hvb Huv]].
      pose proof (hss_rank_core_transitive M rank_laws HM v b Hb Hvb) as Hvcore.
      destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM y v Hycore Hvcore)
        as [y' [Hy' Hyy']].
      apply (proj2 (hcs_finite_image_property_denote M classic _)). cbn [hs_extend].
      exists y'. split.
      + exact (hcs_image_adjoin M classic HM f a b x u x' y v y' Hf Hxx' Hxy Huv Hyy').
      + exact (hcs_finite_adjoin M HM y v y' Hfy Hyy'). }
  apply (hcs_finite_image_property_denote M classic _) in Hproperty as [d [Hd Hfd]].
  cbn [hs_extend] in Hd. apply (hcs_finite_proper M classic HM d c); [|exact Hfd].
  exact (hcs_image_unique M classic HM f a d c Hd Himage).
Qed.

Theorem hcs_finite_surjection M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_finite M a -> hcs_function M f a b ->
  (forall y, hs_membership M y b -> exists x, hs_membership M x a /\ hcs_edge M f x y) ->
  hcs_finite M b.
Proof.
  intros HM f a b Ha Hb Hfinite Hf Hsurj.
  apply (hcs_finite_image M classic rank_laws trichotomy_laws HM f a b b Ha Hb Hfinite Hf).
  intro y. split; [apply Hsurj|]. intros [x [Hx Hxy]].
  exact (proj2 (hcs_function_edge_types M classic HM f a b x y Hf Hxy)).
Qed.

Print Assumptions hcs_image_formula_denote.
Print Assumptions hcs_image_core_exists.
Print Assumptions hcs_finite_image.
Print Assumptions hcs_finite_surjection.
