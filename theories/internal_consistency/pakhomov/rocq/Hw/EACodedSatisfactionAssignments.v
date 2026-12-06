(** Packed assignments in arbitrary original EA models. No decoding into
    external lists and no standard-finiteness assumption is used. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativePredecessor EANativeCodingAlgebra
  EANativeCodingSyntax EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EAAckermannBits EACodedSatisfactionAssignmentsSyntax.
Unset Implicit Arguments.

Definition ecs_assignment M a D n :=
  ean_sequence_bound M a D n /\ forall i, ~ er_order M n i ->
    exists v, ~ er_order M D v /\ ean_field M a D i v.

Section Assignments.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_strict_weak a b : ~ er_order M b a -> er_order M a b.
Proof. intro H. destruct (ean_order_total M classic HM a b); tauto. Qed.

Theorem ecs_assignment_denote rho ta tD tn a D n :
  er_term_denote M rho ta a -> er_term_denote M rho tD D -> er_term_denote M rho tn n ->
  (er_formula_denote M rho (ecs_assignment_formula ta tD tn) <-> ecs_assignment M a D n).
Proof.
  intros Ha HD Hn. unfold ecs_assignment_formula, ecs_assignment.
  rewrite (er_and_denote M classic), (ean_sequence_bound_denote M A rho ta tD tn a D n Ha HD Hn),
    (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (Imp (Not (le (ren_term S tn) (Var 0)))
      (bounded_exists (ren_term S tD)
        (And (Not (le (ecs_lift2 tD) (Var 0)))
          (field_formula (ecs_lift2 ta) (ecs_lift2 tD) (Var 1) (Var 0))))) <->
    (~ er_order M n i -> exists v, ~ er_order M D v /\ ean_field M a D i v)).
  { intro i.
    assert (EN : er_formula_denote M (er_extend M i rho) (le (ren_term S tn) (Var 0)) <-> er_order M n i).
    { apply (er_le_values M A _ _ _ n i); enc_eval A. }
    assert (EV : er_formula_denote M (er_extend M i rho)
      (bounded_exists (ren_term S tD)
        (And (Not (le (ecs_lift2 tD) (Var 0)))
          (field_formula (ecs_lift2 ta) (ecs_lift2 tD) (Var 1) (Var 0)))) <->
      exists v, ~ er_order M D v /\ ean_field M a D i v).
    { rewrite (enc_bounded_exists_denote M classic A (er_extend M i rho)
        (ren_term S tD) _ D ltac:(enc_eval A)).
      assert (F : forall v, er_formula_denote M (er_extend M v (er_extend M i rho))
        (And (Not (le (ecs_lift2 tD) (Var 0)))
          (field_formula (ecs_lift2 ta) (ecs_lift2 tD) (Var 1) (Var 0))) <->
        ~ er_order M D v /\ ean_field M a D i v).
      { intro v. rewrite (er_and_denote M classic). unfold ecs_lift2.
        rewrite (ean_field_denote M classic A (er_extend M v (er_extend M i rho))
          (ren_term S (ren_term S ta)) (ren_term S (ren_term S tD)) (Var 1) (Var 0) a D i v
          ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
        change ((~ er_formula_denote M (er_extend M v (er_extend M i rho))
          (le (ren_term S (ren_term S tD)) (Var 0))) /\ ean_field M a D i v <->
          ~ er_order M D v /\ ean_field M a D i v).
        rewrite (er_le_values M A (er_extend M v (er_extend M i rho))
          (ren_term S (ren_term S tD)) (Var 0) D v ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
      setoid_rewrite F. split.
      - intros [v [_ H]]. now exists v.
      - intros [v [Hv Hfield]]. exists v. split; [now apply ecs_strict_weak|auto]. }
    change (((~ er_formula_denote M (er_extend M i rho) (le (ren_term S tn) (Var 0))) ->
      er_formula_denote M (er_extend M i rho)
        (bounded_exists (ren_term S tD)
          (And (Not (le (ecs_lift2 tD) (Var 0)))
            (field_formula (ecs_lift2 ta) (ecs_lift2 tD) (Var 1) (Var 0))))) <->
      (~ er_order M n i -> exists v, ~ er_order M D v /\ ean_field M a D i v)).
    now rewrite EN, EV. }
  setoid_rewrite E. split.
  - intros [Hb H]. split; [exact Hb|]. intros i Hi. apply H; [now apply ecs_strict_weak|exact Hi].
  - intros [Hb H]. split; [exact Hb|]. intros i _ Hi. exact (H i Hi).
Qed.

Theorem ecs_assignment_access a D n i : ecs_assignment M a D n -> ~ er_order M n i ->
  exists v, ~ er_order M D v /\ ean_field M a D i v.
Proof. intros [_ H]. apply H. Qed.

Theorem ecs_assignment_value_bound a D n i v : ecs_assignment M a D n ->
  ~ er_order M n i -> ean_field M a D i v -> ~ er_order M D v.
Proof.
  intros HA Hi Hv. destruct (ecs_assignment_access a D n i HA Hi) as [u [Hu Hfield]].
  intro HDv. apply Hu.
  exact (proj2 (er_order_proper M A D D u v (er_eq_refl M A D)
    (ean_field_unique M classic HM a D i u v Hfield Hv)) HDv).
Qed.

Theorem ecs_zero_field z D i : er_zero M z -> ean_field M z D i z.
Proof.
  intro Hz. destruct (ean_field_total M classic HM z D i) as [r [Hr Hfield]].
  pose proof (proj1 (erb_order_zero M (ean_model_base_laws M classic HM) r z Hz) Hr) as E.
  exact (proj1 (ean_field_proper M classic A z z D D i i r z
    (er_eq_refl M A z) (er_eq_refl M A D) (er_eq_refl M A i) E) Hfield).
Qed.

Theorem ecs_zero_assignment z D n : er_zero M z -> ~ er_order M D z -> ecs_assignment M z D n.
Proof.
  intros Hz HD. split.
  - destruct (er_binary_total M A 1 D n) as [k Hk].
    apply (proj2 (ean_sequence_bound_fits M HM z D n k Hk)).
    exact (ean_zero_fits M classic HM z k Hz).
  - intros i _. exists z. split; [exact HD|now apply ecs_zero_field].
Qed.

Lemma ecs_value_fits x D : ~ er_order M D x -> enc_exp_fits M x D.
Proof.
  intros Hx e He Hex. apply Hx. destruct (er_unary_total M A 0 D) as [s Hs].
  apply (ean_order_transitive M classic HM D s x (ean_successor_le M classic HM D s Hs)).
  exact (ean_order_transitive M classic HM s e x
    (ean_exponent_index_successor M classic HM D s e Hs He) Hex).
Qed.

Theorem ecs_push_assignment a D n sn x b : er_successor M n sn ->
  ecs_assignment M a D n -> ~ er_order M D x -> ean_prepend M a D x b ->
  ecs_assignment M b D sn.
Proof.
  intros Hn [Hcap Hvals] Hx Hpush. pose proof (ecs_value_fits x D Hx) as Hfit. split.
  - exact (ean_prepend_bound M classic HM a D x b n sn Hn Hcap Hfit Hpush).
  - intros i Hi. destruct (ean_predecessor_cases M classic HM i) as [Hz|[j [_ Hj]]].
    + exists x. split; [exact Hx|]. exact (ean_prepend_first M classic HM a D x b i Hz Hfit Hpush).
    + assert (Hjbound : ~ er_order M n j).
      { intro Hnj. apply Hi. exact (proj1 (ean_successor_order M classic HM n j sn i Hn Hj) Hnj). }
      destruct (Hvals j Hjbound) as [v [Hv Hfield]]. exists v. split; [exact Hv|].
      exact (ean_prepend_field M classic HM a D x b j i v Hj Hfit Hpush Hfield).
Qed.

Theorem ecs_push_total a D n sn x : er_successor M n sn ->
  ecs_assignment M a D n -> ~ er_order M D x ->
  exists b, ecs_assignment M b D sn /\ ean_prepend M a D x b.
Proof.
  intros Hn HA Hx. destruct (ean_prepend_total M HM a D x) as [b Hb]. exists b.
  split; [exact (ecs_push_assignment a D n sn x b Hn HA Hx Hb)|exact Hb].
Qed.

Theorem ecs_push_unique a D x b c : ean_prepend M a D x b -> ean_prepend M a D x c ->
  er_equality M b c.
Proof.
  apply (eaa_prepend_unique M HM a a D x x b c (er_eq_refl M A a) (er_eq_refl M A x)).
Qed.

Theorem ecs_push_access a D x b i si v : ~ er_order M D x -> er_successor M i si ->
  ean_prepend M a D x b -> (ean_field M b D si v <-> ean_field M a D i v).
Proof.
  intros Hx Hi Hpush. pose proof (ecs_value_fits x D Hx) as Hfit.
  symmetry.
  exact (ean_shift_field_iff M classic HM b D a i si v Hi
    (proj1 (ean_prepend_split M classic HM a D x b Hfit Hpush))).
Qed.

End Assignments.

Print Assumptions ecs_assignment_denote.
Print Assumptions ecs_assignment_access.
Print Assumptions ecs_assignment_value_bound.
Print Assumptions ecs_zero_assignment.
Print Assumptions ecs_push_total.
Print Assumptions ecs_push_unique.
Print Assumptions ecs_push_access.
