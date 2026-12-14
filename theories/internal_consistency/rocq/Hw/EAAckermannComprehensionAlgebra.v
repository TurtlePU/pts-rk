(** Small value-level facts for bounded Ackermann subset construction. *)
From Stdlib Require Import Lists.List Setoid Morphisms.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EARelationalValueHelpers EANativeModelLaws EANativeOrder
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeCodingAlgebra EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EAAckermannBits.
Import ListNotations.
Unset Implicit Arguments.

Definition eaa_predicate_at M p rho k i := exists v,
  er_addition M k i v /\ er_formula_denote M (er_extend M v rho) p.
Definition eaa_sum_le M k n C := exists v, er_addition M k n v /\ er_order M v C.

Section ConstructionAlgebra.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eaa_member_of_field c o i r : eaa_one M o -> ean_field M c o i r ->
  (eaa_member M i c <-> er_equality M r o).
Proof.
  intros Ho Hr. rewrite (eaa_member_one M classic HM i c o Ho). split.
  - exact (ean_field_unique M classic HM c o i r o Hr).
  - intro E. exact (proj1 (ean_field_proper M classic A c c o o i i r o
      (er_eq_refl M A c) (er_eq_refl M A o) (er_eq_refl M A i) E) Hr).
Qed.

Lemma eaa_choose_digit u o (P : Prop) : eaa_one M o -> enc_exp_fits M u o ->
  exists r, er_order M r u /\ enc_exp_fits M r o /\
    (er_equality M r o <-> er_equality M u o /\ P).
Proof.
  intros Ho Hu. destruct (eaa_classical_cases classic P) as [HP|HP].
  - exists u. split; [apply ean_order_reflexive; assumption|]. split; [exact Hu|tauto].
  - destruct (er_zero_total M A) as [z Hz]. exists z.
    split; [exact (ean_zero_le M classic HM z u Hz)|].
    split; [exact (ean_zero_fits M classic HM z o Hz)|].
    split; [|tauto]. intro E. exfalso. apply (eaa_one_nonzero M classic HM o Ho).
    exact (proj1 (er_zero_proper M A z o E) Hz).
Qed.

Lemma eaa_prepend_eval rho td tw tr d w r e :
  er_term_denote M rho td d -> er_term_denote M rho tw w -> er_term_denote M rho tr r ->
  ean_prepend M d w r e -> er_term_denote M rho (add (mul (exp2 tw) td) tr) e.
Proof. intros Hd Hw Hr [b [v [Hb [Hv He]]]]. enc_eval A. Qed.

Lemma eaa_prepend_order d q w r u e c : er_order M d q -> er_order M r u ->
  ean_prepend M d w r e -> ean_prepend M q w u c -> er_order M e c.
Proof.
  intros Hd Hr He Hc. pose (rho := enc_values M [d;q;w;r;u]).
  apply (proj1 (er_le_values M A rho
    (add (mul (exp2 (Var 2)) (Var 0)) (Var 3))
    (add (mul (exp2 (Var 2)) (Var 1)) (Var 4)) e c
    (eaa_prepend_eval rho (Var 0) (Var 2) (Var 3) d w r e
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) He)
    (eaa_prepend_eval rho (Var 1) (Var 2) (Var 4) q w u c
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hc))).
  apply (ent_add_monotone M classic HM).
  - apply (ent_mul_monotone_left M classic HM).
    exact (proj2 (er_le_values M A rho (Var 0) (Var 1) d q
      ltac:(enc_eval A) ltac:(enc_eval A)) Hd).
  - exact (proj2 (er_le_values M A rho (Var 3) (Var 4) r u
      ltac:(enc_eval A) ltac:(enc_eval A)) Hr).
Qed.

Lemma eaa_add_shift k sk i si v : er_successor M k sk -> er_successor M i si ->
  (er_addition M sk i v <-> er_addition M k si v).
Proof.
  intros Hk Hi. pose (rho := enc_values M [k;i]).
  assert (E : ent_equal M A rho (add (succ (Var 0)) (Var 1))
      (add (Var 0) (succ (Var 1)))).
  { setoid_rewrite (ent_successor_add M classic HM rho).
    setoid_rewrite (ent_add_successor M HM rho). reflexivity. }
  rewrite <- (erv_binary M A rho 0 (succ (Var 0)) (Var 1) sk i v
    ltac:(enc_eval A) ltac:(enc_eval A)).
  rewrite <- (erv_binary M A rho 0 (Var 0) (succ (Var 1)) k si v
    ltac:(enc_eval A) ltac:(enc_eval A)).
  exact (er_equal_term_evaluations M A rho _ _ E v).
Qed.

Lemma eaa_add_zero_left z i v : er_zero M z ->
  (er_addition M z i v <-> er_equality M v i).
Proof.
  intro Hz. pose (rho := enc_values M [i]).
  rewrite <- (erv_binary M A rho 0 zero (Var 0) z i v Hz ltac:(enc_eval A)).
  rewrite (er_equal_term_evaluations M A rho _ _ (ent_zero_add M classic HM rho (Var 0)) v).
  cbn [er_term_denote rho enc_values]. split; intro E; apply er_eq_sym; assumption.
Qed.

Lemma eaa_predicate_at_proper p rho k l i j : er_equality M k l -> er_equality M i j ->
  (eaa_predicate_at M p rho k i <-> eaa_predicate_at M p rho l j).
Proof.
  intros Ek Ei. unfold eaa_predicate_at.
  split; intros [v [Hv H]]; exists v; split; [|exact H| |exact H].
  - exact (proj1 (er_binary_proper M A 0 k l i j v v Ek Ei (er_eq_refl M A v)) Hv).
  - exact (proj2 (er_binary_proper M A 0 k l i j v v Ek Ei (er_eq_refl M A v)) Hv).
Qed.

Lemma eaa_predicate_value_proper p rho v w : er_equality M v w ->
  (er_formula_denote M (er_extend M v rho) p <-> er_formula_denote M (er_extend M w rho) p).
Proof.
  intro E. apply (er_formula_valuation_proper M A).
  intros [|j]; cbn; [exact E|apply er_eq_refl, A].
Qed.

Lemma eaa_predicate_at_value p rho k i v : er_addition M k i v ->
  (eaa_predicate_at M p rho k i <-> er_formula_denote M (er_extend M v rho) p).
Proof.
  intro Hv. split.
  - intros [w [Hw H]]. exact (proj1 (eaa_predicate_value_proper p rho w v
      (er_binary_unique M A 0 k i w v Hw Hv)) H).
  - intro H. exists v; auto.
Qed.

Lemma eaa_predicate_at_zero p rho z i : er_zero M z ->
  (eaa_predicate_at M p rho z i <-> er_formula_denote M (er_extend M i rho) p).
Proof.
  intro Hz. apply eaa_predicate_at_value.
  exact (proj2 (eaa_add_zero_left z i i Hz) (er_eq_refl M A i)).
Qed.

Lemma eaa_predicate_at_shift p rho k sk i si :
  er_successor M k sk -> er_successor M i si ->
  (eaa_predicate_at M p rho sk i <-> eaa_predicate_at M p rho k si).
Proof.
  intros Hk Hi. unfold eaa_predicate_at.
  setoid_rewrite (eaa_add_shift k sk i si); assumption || reflexivity.
Qed.

Lemma eaa_sum_le_denote rho tk tn tC k n C :
  er_term_denote M rho tk k -> er_term_denote M rho tn n -> er_term_denote M rho tC C ->
  (er_formula_denote M rho (le (add tk tn) tC) <-> eaa_sum_le M k n C).
Proof.
  intros Hk Hn HC. destruct (er_binary_total M A 0 k n) as [v Hv].
  rewrite (er_le_values M A rho (add tk tn) tC v C ltac:(enc_eval A) HC).
  split; [intro H; exists v; auto|]. intros [w [Hw H]].
  exact (proj1 (er_order_proper M A w v C C
    (er_binary_unique M A 0 k n w v Hw Hv) (er_eq_refl M A C)) H).
Qed.

Lemma eaa_sum_le_shift k sk n sn C : er_successor M k sk -> er_successor M n sn ->
  eaa_sum_le M k sn C -> eaa_sum_le M sk n C.
Proof. intros Hk Hn [v [Hv H]]. exists v. split; [|exact H].
  exact (proj2 (eaa_add_shift k sk n sn v Hk Hn) Hv). Qed.

Lemma eaa_sum_le_left k n C : eaa_sum_le M k n C -> er_order M k C.
Proof. intros [v [Hv H]]. exact (ean_order_transitive M classic HM k v C
  (ean_add_lower_left M classic HM k n v Hv) H). Qed.

End ConstructionAlgebra.

Print Assumptions eaa_choose_digit.
Print Assumptions eaa_prepend_order.
Print Assumptions eaa_predicate_at_shift.
