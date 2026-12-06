(** Downward closure of the literal double-superexponential cut.  Only the
    exact halving graph and the already proved tower cut are used. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Hw Require Import Syntax Theories TraceFormulas EAInterpretation
  EARelationalSemantics EARelationalModelLaws EANativeOrder EANativeInduction
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeCodingAlgebra EANativeCodingSyntax
  EANativeEvalTactics EANativeDivision EANativeCutSum EASumSemantics
  EACutSumSemantics EAPredicateCut.
Import ListNotations.
Unset Implicit Arguments.

Section HalvingOrder.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecd_half_bounds rho n q : er_formula_denote M rho (half_graph_formula n q) ->
  ent_order M A rho (add q q) n /\ ~ent_order M A rho (succ (succ (add q q))) n.
Proof.
  unfold half_graph_formula. rewrite (er_or_denote M classic).
  change (ent_equal M A rho n (add q q) \/ ent_equal M A rho n (succ (add q q)) ->
    ent_order M A rho (add q q) n /\ ~ent_order M A rho (succ (succ (add q q))) n).
  intros [E|E]; setoid_rewrite E; split.
  - apply ent_order_reflexive; assumption.
  - intro H. apply (ent_successor_strict M classic HM rho (add q q)).
    exact (ent_order_transitive M classic HM rho (succ (add q q)) (succ (succ (add q q)))
      (add q q) (ent_order_step M classic HM rho _ _ (ent_order_reflexive M classic HM rho _)) H).
  - apply ent_order_step, ent_order_reflexive; assumption.
  - apply ent_successor_strict; assumption.
Qed.

Lemma ecd_double_successor rho q : ent_equal M A rho
  (add (succ q) (succ q)) (succ (succ (add q q))).
Proof.
  setoid_rewrite (ent_add_successor M HM rho (succ q) q).
  setoid_rewrite (ent_add_commutative M classic HM rho (succ q) q).
  setoid_rewrite (ent_add_successor M HM rho q q). reflexivity.
Qed.

Theorem ecd_half_term_monotone rho x y q r :
  ent_order M A rho x y ->
  er_formula_denote M rho (half_graph_formula x q) ->
  er_formula_denote M rho (half_graph_formula y r) -> ent_order M A rho q r.
Proof.
  intros Hxy Hx Hy. apply ecd_half_bounds in Hx as [Hx _].
  apply ecd_half_bounds in Hy as [_ Hy]. apply classic. intro Hqr. apply Hy.
  pose proof (proj1 (ent_strict_order M classic HM rho r q) Hqr) as Hsq.
  pose proof (ent_add_monotone M classic HM rho (succ r) (succ r) q q Hsq Hsq) as Hd.
  setoid_rewrite (ecd_double_successor rho r) in Hd.
  exact (ent_order_transitive M classic HM rho (succ (succ (add r r))) (add q q) y Hd
    (ent_order_transitive M classic HM rho (add q q) x y Hx Hxy)).
Qed.

Theorem ecd_half_monotone x y q r : er_order M x y ->
  ean_half_relation M x q -> ean_half_relation M y r -> er_order M q r.
Proof.
  intros Hxy Hx Hy. pose (rho := enc_values M [x;y;q;r]).
  apply (proj1 (er_le_values M A rho (Var 2) (Var 3) q r ltac:(enc_eval A) ltac:(enc_eval A))).
  apply (ecd_half_term_monotone rho (Var 0) (Var 1) (Var 2) (Var 3)).
  - exact (proj2 (er_le_values M A rho (Var 0) (Var 1) x y ltac:(enc_eval A) ltac:(enc_eval A)) Hxy).
  - exact (proj2 (ean_half_variables M classic A rho 0 2) Hx).
  - exact (proj2 (ean_half_variables M classic A rho 1 3) Hy).
Qed.

Theorem ecd_initial_segment : epn_initial_segment M (eas_domain M double_superexp_cut_template).
Proof.
  intros x y Hxy Hy. apply (proj1 (eanc_double_cut_denote M classic A y)) in Hy as [r [Hr Hcut]].
  destruct (ean_half_witness M classic HM x) as [q [_ Hq]].
  apply (proj2 (eanc_double_cut_denote M classic A x)). exists q. split; [exact Hq|].
  exact (eas_superexp_downward M classic HM q r Hcut (ecd_half_monotone x y q r Hxy Hq Hr)).
Qed.

End HalvingOrder.
Print Assumptions ecd_half_monotone.
Print Assumptions ecd_initial_segment.
