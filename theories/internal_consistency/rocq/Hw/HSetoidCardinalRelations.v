(** Definable internal functions and equinumerosity for cardinal representatives.
    Every displayed semantic relation has an actual first-order H formula. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCardinalSets HSetoidDenoteTactics.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_edge_template :=
  Ex (And (mem (Var 0) (Var 1)) (h_opair_formula (Var 2) (Var 3) (Var 0))).
Definition hcs_edge_formula f a b := h_instance hcs_edge_template [f; a; b].

Theorem hcs_edge_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_edge_template <-> hcs_edge M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_edge_template, hcs_edge.
  rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite hss_denote_mem. setoid_rewrite (hcs_opair_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hcs_edge_formula_denote M (classic : h_classical) rho f a b :
  hs_formula_denote M rho (hcs_edge_formula f a b) <->
  hcs_edge M (hs_term_denote M rho f) (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hcs_edge_formula. rewrite hss_instance_denote, (hcs_edge_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Definition hcs_typed_template :=
  All (Imp (mem (Var 0) (Var 1))
    (Ex (And (mem (Var 0) (Var 3))
      (Ex (And (mem (Var 0) (Var 5)) (h_opair_formula (Var 1) (Var 0) (Var 2))))))).
Definition hcs_total_template :=
  All (Imp (mem (Var 0) (Var 2))
    (Ex (And (mem (Var 0) (Var 4)) (hcs_edge_formula (Var 2) (Var 1) (Var 0))))).
Definition hcs_functional_template :=
  All (All (All (Imp
    (And (hcs_edge_formula (Var 3) (Var 2) (Var 1)) (hcs_edge_formula (Var 3) (Var 2) (Var 0)))
    (Eq (Var 1) (Var 0))))).
Definition hcs_injective_template :=
  All (All (All (Imp
    (And (hcs_edge_formula (Var 3) (Var 2) (Var 0)) (hcs_edge_formula (Var 3) (Var 1) (Var 0)))
    (Eq (Var 2) (Var 1))))).
Definition hcs_surjective_template :=
  All (Imp (mem (Var 0) (Var 3))
    (Ex (And (mem (Var 0) (Var 3)) (hcs_edge_formula (Var 2) (Var 0) (Var 1))))).
Definition hcs_function_template :=
  And hcs_typed_template (And hcs_total_template hcs_functional_template).
Definition hcs_bijection_template :=
  And hcs_function_template (And hcs_injective_template hcs_surjective_template).
Definition hcs_bijection_formula f a b := h_instance hcs_bijection_template [f; a; b].
Definition hcs_equinumerous_template := Ex hcs_bijection_template.
Definition hcs_equinumerous_formula a b := h_instance hcs_equinumerous_template [a; b].

Ltac hcs_semantics M classic :=
  hss_denote_with M classic ltac:(
    first [progress setoid_rewrite (hcs_edge_formula_denote M classic)
      |progress setoid_rewrite (hcs_opair_formula_denote M classic)]).

Theorem hcs_typed_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_typed_template <->
  forall t, hs_membership M t (rho 0) -> exists x y,
    hs_membership M x (rho 1) /\ hs_membership M y (rho 2) /\ hcs_opair M x y t.
Proof.
  unfold hcs_typed_template. hcs_semantics M classic.
  split; intros H t Ht; specialize (H t Ht).
  - destruct H as [x [Hx [y [Hy Hxy]]]]. exists x,y. auto.
  - destruct H as [x [y [Hx [Hy Hxy]]]]. exists x. split; [exact Hx|]. exists y. auto.
Qed.

Theorem hcs_total_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_total_template <->
  forall x, hs_membership M x (rho 1) -> exists y,
    hs_membership M y (rho 2) /\ hcs_edge M (rho 0) x y.
Proof. unfold hcs_total_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_functional_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_functional_template <->
  forall x y z, hcs_edge M (rho 0) x y -> hcs_edge M (rho 0) x z -> hs_equality M y z.
Proof.
  unfold hcs_functional_template.
  assert (all_law : forall env body, hs_formula_denote M env (All body) <->
      @all (hs_carrier M) (fun x => hs_formula_denote M (hs_extend M x env) body))
    by (intros; reflexivity).
  repeat setoid_rewrite all_law.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_edge_formula_denote M classic). setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend].
  split; intros H x y z.
  - intros H1 H2. apply (H x y z). split; assumption.
  - intros [H1 H2]. exact (H x y z H1 H2).
Qed.

Theorem hcs_injective_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_injective_template <->
  forall x y z, hcs_edge M (rho 0) x z -> hcs_edge M (rho 0) y z -> hs_equality M x y.
Proof.
  unfold hcs_injective_template.
  assert (all_law : forall env body, hs_formula_denote M env (All body) <->
      @all (hs_carrier M) (fun x => hs_formula_denote M (hs_extend M x env) body))
    by (intros; reflexivity).
  repeat setoid_rewrite all_law.
  setoid_rewrite hss_denote_imp. setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hcs_edge_formula_denote M classic). setoid_rewrite hss_denote_eq.
  cbn [hs_term_denote hs_extend].
  split; intros H x y z.
  - intros H1 H2. apply (H x y z). split; assumption.
  - intros [H1 H2]. exact (H x y z H1 H2).
Qed.

Theorem hcs_surjective_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_surjective_template <->
  forall y, hs_membership M y (rho 2) -> exists x,
    hs_membership M x (rho 1) /\ hcs_edge M (rho 0) x y.
Proof. unfold hcs_surjective_template. hcs_semantics M classic. reflexivity. Qed.

Theorem hcs_function_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_function_template <-> hcs_function M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_function_template. rewrite !(hss_denote_and M classic).
  rewrite (hcs_typed_template_denote M classic), (hcs_total_template_denote M classic),
    (hcs_functional_template_denote M classic).
  split; [intros [Ht [Htotal Hfunc]]; now constructor|intros [Ht Htotal Hfunc]; auto].
Qed.

Theorem hcs_bijection_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_bijection_template <-> hcs_bijection M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_bijection_template. rewrite !(hss_denote_and M classic).
  rewrite (hcs_function_template_denote M classic), (hcs_injective_template_denote M classic),
    (hcs_surjective_template_denote M classic).
  split; [intros [Hf [Hi Hs]]; now constructor|intros [Hf Hi Hs]; auto].
Qed.

Theorem hcs_equinumerous_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_equinumerous_template <-> hcs_equinumerous M (rho 0) (rho 1).
Proof.
  unfold hcs_equinumerous_template, hcs_equinumerous. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hcs_bijection_template_denote M classic). cbn [hs_extend]. reflexivity.
Qed.

Theorem hcs_bijection_formula_denote M (classic : h_classical) rho f a b :
  hs_formula_denote M rho (hcs_bijection_formula f a b) <->
  hcs_bijection M (hs_term_denote M rho f) (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hcs_bijection_formula. rewrite hss_instance_denote, (hcs_bijection_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_equinumerous_formula_denote M (classic : h_classical) rho a b :
  hs_formula_denote M rho (hcs_equinumerous_formula a b) <->
  hcs_equinumerous M (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold hcs_equinumerous_formula. rewrite hss_instance_denote, (hcs_equinumerous_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_bijection_template_scoped : scoped 3 hcs_bijection_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_bijection_template_language : formula_wf TH hcs_bijection_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_equinumerous_template_scoped : scoped 2 hcs_equinumerous_template = true.
Proof. vm_compute. reflexivity. Qed.
Theorem hcs_equinumerous_template_language : formula_wf TH hcs_equinumerous_template = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hcs_edge_transport M (classic : h_classical) : hs_model M -> forall f a a' b b',
  hs_equality M a a' -> hs_equality M b b' -> hcs_edge M f a b -> hcs_edge M f a' b'.
Proof.
  intros HM f a a' b b' Ea Eb [t [Ht Hop]]. exists t. split; [exact Ht|].
  eapply hcs_opair_transport; [exact classic|exact HM|exact Ea|exact Eb| |exact Hop].
  now apply hs_model_reflexive.
Qed.

Theorem hcs_function_edge_types M (classic : h_classical) : hs_model M -> forall f a b x y,
  hcs_function M f a b -> hcs_edge M f x y -> hs_membership M x a /\ hs_membership M y b.
Proof.
  intros HM f a b x y Hf [t [Ht Hxy]]. destruct (hcf_typed M f a b Hf t Ht)
    as [u [v [Hu [Hv Huv]]]].
  destruct (hcs_opair_injective M classic HM x y u v t Hxy Huv) as [Ex Ey]. split.
  - apply (proj2 (hs_model_membership_congruent M classic HM x u a a Ex (hs_model_reflexive M HM a))). exact Hu.
  - apply (proj2 (hs_model_membership_congruent M classic HM y v b b Ey (hs_model_reflexive M HM b))). exact Hv.
Qed.

Theorem hcs_function_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall f a b,
  hss_rank_core M a -> hss_rank_core M b -> hcs_function M f a b -> hss_rank_core M f.
Proof.
  intros HM f a b Ha Hb Hf.
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [p [Hp Hproduct]].
  eapply hss_rank_core_subset_closed; [exact classic|exact HM|exact Hp|].
  intros t Ht. destruct (hcf_typed M f a b Hf t Ht) as [x [y [Hx [Hy Hxy]]]].
  apply (proj2 (Hproduct t)). exists x. split; [exact Hx|]. exists y. auto.
Qed.

Print Assumptions hcs_bijection_template_denote.
Print Assumptions hcs_equinumerous_formula_denote.
Print Assumptions hcs_function_core.
