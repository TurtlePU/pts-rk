(** The native addition construction denotes the unchanged H graph formulas.
    Bounds on predecessor values are recovered from the no-junk condition. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidCardinalSets
  HNativeBoundedGraphs HNativeAdditionBase HNativeAddition.
Unset Implicit Arguments.

Definition hna_bounded_down M d f a b := forall j, hs_membership M j b ->
  exists r, hs_membership M r d /\ hnb_rel M f a j r.
Definition hna_bounded_union M d f a b c := forall x, hs_membership M x c <->
  hs_membership M x a \/ exists j, hs_membership M j b /\
    exists r, hs_membership M r d /\ hnb_rel M f a j r /\
      (hs_equality M x r \/ hs_membership M x r).

Local Opaque h_relation_formula h_graph_no_junk_formula.

Theorem hna_bounded_down_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_add_predecessors_template <->
  hna_bounded_down M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_add_predecessors_template, hna_bounded_down.
  rewrite hss_denote_all. setoid_rewrite hss_denote_imp.
  setoid_rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_bounded_down_formula_denote M (classic : h_classical) rho d f a b :
  hs_formula_denote M rho (h_add_predecessors_formula d f a b) <->
  hna_bounded_down M (hs_term_denote M rho d) (hs_term_denote M rho f)
    (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  unfold h_add_predecessors_formula. rewrite hss_instance_denote,
    (hna_bounded_down_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_bounded_union_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_add_union_template <->
  hna_bounded_union M (rho 0) (rho 1) (rho 2) (rho 3) (rho 4).
Proof.
  unfold h_add_union_template, hna_bounded_union. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic).
  setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hss_denote_ex M classic).
  repeat setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hss_denote_or M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem]. reflexivity.
Qed.

Theorem hna_bounded_union_formula_denote M (classic : h_classical) rho d f a b c :
  hs_formula_denote M rho (h_add_union_formula d f a b c) <->
  hna_bounded_union M (hs_term_denote M rho d) (hs_term_denote M rho f)
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_add_union_formula. rewrite hss_instance_denote,
    (hna_bounded_union_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_bounded_down_iff M (classic : h_classical) (HM : hs_model M) d f a b :
  hnb_no_junk M d f -> (hna_bounded_down M d f a b <-> hna_down M f a b).
Proof.
  intro Hnj. split.
  - intros H j Hj. destruct (H j Hj) as [r [_ Hr]]. exists r. exact Hr.
  - intros H j Hj. destruct (H j Hj) as [r Hr]. exists r. split; [|exact Hr].
    exact (proj2 (proj2 (hnb_no_junk_range M classic HM d f a j r Hnj Hr))).
Qed.

Theorem hna_bounded_union_iff M (classic : h_classical) (HM : hs_model M) d f a b c :
  hnb_no_junk M d f -> (hna_bounded_union M d f a b c <-> hna_union M f a b c).
Proof.
  intro Hnj.
  assert (E : forall x,
    (hs_membership M x a \/ exists j, hs_membership M j b /\
      exists r, hs_membership M r d /\ hnb_rel M f a j r /\
        (hs_equality M x r \/ hs_membership M x r)) <->
    (hs_membership M x a \/ exists j r, hs_membership M j b /\
      hnb_rel M f a j r /\ (hs_equality M x r \/ hs_membership M x r))).
  { intro x. split; intros [H|H]; try now left.
    - destruct H as [j [Hj [r [_ [Hr Hx]]]]]. right. exists j,r. auto.
    - destruct H as [j [r [Hj [Hr Hx]]]]. right. exists j. split; [exact Hj|].
      exists r. split.
      + exact (proj2 (proj2 (hnb_no_junk_range M classic HM d f a j r Hnj Hr))).
      + auto. }
  unfold hna_bounded_union, hna_union. setoid_rewrite E. reflexivity.
Qed.

Theorem hna_functional_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho h_graph_functional_template <-> hna_functional M (rho 0).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  pose proof (hss_denote_imp M) as imp_law.
  change (forall env l r, hs_formula_denote M env (Imp l r) <->
    Basics.impl (hs_formula_denote M env l) (hs_formula_denote M env r)) in imp_law.
  unfold h_graph_functional_template, hna_functional.
  repeat setoid_rewrite all_law. setoid_rewrite imp_law.
  setoid_rewrite (hss_denote_and M classic).
  repeat setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend]. split.
  - intros H a b c v Hc Hv. apply (H a b c v). auto.
  - intros H a b c v [Hc Hv]. exact (H a b c v Hc Hv).
Qed.

Theorem hna_functional_formula_denote M (classic : h_classical) rho f :
  hs_formula_denote M rho (h_graph_functional_formula f) <->
  hna_functional M (hs_term_denote M rho f).
Proof.
  unfold h_graph_functional_formula. rewrite hss_instance_denote,
    (hna_functional_template_denote M classic). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Local Opaque h_add_predecessors_formula h_add_union_formula h_graph_functional_formula.

Theorem hna_recursion_template_denote M (classic : h_classical) (HM : hs_model M) rho :
  hnb_no_junk M (rho 0) (rho 1) ->
  (hs_formula_denote M rho h_add_recursion_template <-> hna_recursion M (rho 0) (rho 1)).
Proof.
  pose proof (hss_denote_all M) as all_law.
  change (forall env body, hs_formula_denote M env (All body) <->
    @all _ (fun x => hs_formula_denote M (hs_extend M x env) body)) in all_law.
  intro Hnj. unfold h_add_recursion_template, hna_recursion.
  repeat setoid_rewrite all_law. setoid_rewrite (hss_denote_iff M classic).
  repeat setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  setoid_rewrite (hna_bounded_down_formula_denote M classic).
  setoid_rewrite (hna_bounded_union_formula_denote M classic).
  cbn [hs_formula_denote hs_term_denote hs_extend mem].
  setoid_rewrite (hna_bounded_down_iff M classic HM (rho 0) (rho 1) _ _ Hnj).
  setoid_rewrite (hna_bounded_union_iff M classic HM (rho 0) (rho 1) _ _ _ Hnj).
  reflexivity.
Qed.

Theorem hna_recursion_formula_denote M (classic : h_classical) (HM : hs_model M) rho d f :
  hnb_no_junk M (hs_term_denote M rho d) (hs_term_denote M rho f) ->
  (hs_formula_denote M rho (h_add_recursion_formula d f) <->
    hna_recursion M (hs_term_denote M rho d) (hs_term_denote M rho f)).
Proof.
  intro Hnj. unfold h_add_recursion_formula. rewrite hss_instance_denote.
  apply hna_recursion_template_denote; assumption.
Qed.

Local Opaque h_add_recursion_formula.

Theorem hna_spec_template_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho h_add_spec_template <-> hna_spec M (rho 0) (rho 1).
Proof.
  unfold h_add_spec_template, hna_spec.
  repeat rewrite (hss_denote_and M classic).
  rewrite (hss_ordinal_instance_denote M classic),
    (hnb_no_junk_formula_denote M classic), (hna_functional_formula_denote M classic).
  cbn [hs_term_denote]. split.
  - intros [Hd [Hnj [Hfun Hrec]]].
    split; [exact Hd|]. split; [exact Hnj|]. split; [exact Hfun|].
    apply (proj1 (hna_recursion_formula_denote M classic HM rho (Var 0) (Var 1) Hnj)). exact Hrec.
  - intros [Hd [Hnj [Hfun Hrec]]].
    split; [exact Hd|]. split; [exact Hnj|]. split; [exact Hfun|].
    apply (proj2 (hna_recursion_formula_denote M classic HM rho (Var 0) (Var 1) Hnj)). exact Hrec.
Qed.

Theorem hna_spec_formula_denote M (classic : h_classical) (HM : hs_model M) rho d f :
  hs_formula_denote M rho (h_add_spec_formula d f) <->
  hna_spec M (hs_term_denote M rho d) (hs_term_denote M rho f).
Proof.
  unfold h_add_spec_formula. rewrite hss_instance_denote,
    (hna_spec_template_denote M classic HM). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Definition hna_window M d a b c := hss_ordinal M d /\ hss_rank_margin M 4 d /\
  exists f, hna_spec M d f /\ hnb_rel M f a b c.
Definition hna_interior M a b c := exists d, hna_window M d a b c.

Local Opaque h_add_spec_formula.

Theorem hna_window_template_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho h_add_window_template <->
  hna_window M (rho 0) (rho 1) (rho 2) (rho 3).
Proof.
  unfold h_add_window_template, hna_window.
  repeat rewrite (hss_denote_and M classic).
  rewrite (hss_ordinal_instance_denote M classic),
    (hss_rank_margin_instance_denote M classic), (hss_denote_ex M classic).
  setoid_rewrite (hss_denote_and M classic).
  setoid_rewrite (hna_spec_formula_denote M classic HM).
  setoid_rewrite (hnb_relation_formula_denote M classic).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hna_window_formula_denote M (classic : h_classical) (HM : hs_model M) rho d a b c :
  hs_formula_denote M rho (h_add_window_formula d a b c) <->
  hna_window M (hs_term_denote M rho d) (hs_term_denote M rho a)
    (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_add_window_formula. rewrite hss_instance_denote,
    (hna_window_template_denote M classic HM). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hna_interior_template_denote M (classic : h_classical) (HM : hs_model M) rho :
  hs_formula_denote M rho h_add_interior_template <->
  hna_interior M (rho 0) (rho 1) (rho 2).
Proof.
  unfold h_add_interior_template, hna_interior. rewrite (hss_denote_ex M classic).
  setoid_rewrite (hna_window_formula_denote M classic HM).
  cbn [hs_term_denote hs_extend]. reflexivity.
Qed.

Theorem hna_interior_formula_denote M (classic : h_classical) (HM : hs_model M) rho a b c :
  hs_formula_denote M rho (h_add_interior_formula a b c) <->
  hna_interior M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold h_add_interior_formula. rewrite hss_instance_denote,
    (hna_interior_template_denote M classic HM). cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Print Assumptions hna_spec_formula_denote.
Print Assumptions hna_interior_formula_denote.
