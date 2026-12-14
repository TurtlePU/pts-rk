(** Exact denotation of the bounded comprehension induction predicate. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeEvalTactics EAAckermannSyntax EAAckermannBits
  EAAckermannComprehensionSyntax EAAckermannComprehensionAlgebra.
Unset Implicit Arguments.

Definition eaa_filtered_prefix M p rho c d k n := forall i, er_order M i n ->
  (eaa_member M i d <-> eaa_member M i c /\ eaa_predicate_at M p rho k i).
Definition eaa_filter_stage M p rho C n := forall k c,
  er_order M k C -> er_order M c C -> eaa_sum_le M k n C ->
  exists d, er_order M d c /\ eaa_filtered_prefix M p rho c d k n.

Section ComprehensionSemantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eaa_filter_matrix_denote rho p C n k c d i :
  er_formula_denote M (er_extend M i (er_extend M d (er_extend M c
    (er_extend M k (er_extend M n (er_extend M C rho)))))) (eaa_filter_matrix p) <->
  (eaa_member M i d <-> eaa_member M i c /\ eaa_predicate_at M p rho k i).
Proof.
  pose (tau := er_extend M i (er_extend M d (er_extend M c
    (er_extend M k (er_extend M n (er_extend M C rho)))))).
  fold tau.
  unfold eaa_filter_matrix. rewrite (er_iff_denote M classic), (er_and_denote M classic).
  rewrite (eaa_member_denote M classic HM tau (Var 0) (Var 1) i d
    ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM tau (Var 0) (Var 2) i c
    ltac:(enc_eval A) ltac:(enc_eval A)).
  destruct (er_binary_total M A 0 k i) as [v Hv].
  rewrite (eaa_instance_denote M A tau rho p 6 (add (Var 3) (Var 0)) v
    ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)).
  rewrite (eaa_predicate_at_value M HM p rho k i v Hv). reflexivity.
Qed.

Lemma eaa_filter_prefix_denote rho p C n k c d :
  er_formula_denote M (er_extend M d (er_extend M c
    (er_extend M k (er_extend M n (er_extend M C rho))))) (eaa_filter_prefix_formula p) <->
  eaa_filtered_prefix M p rho c d k n.
Proof.
  unfold eaa_filter_prefix_formula.
  rewrite (enc_bounded_forall_denote M A (er_extend M d (er_extend M c (er_extend M k (er_extend M n (er_extend M C rho))))) (Var 3) _ n ltac:(enc_eval A)).
  setoid_rewrite eaa_filter_matrix_denote. reflexivity.
Qed.

Lemma eaa_filter_witness_denote rho p C n k c :
  er_formula_denote M (er_extend M c (er_extend M k (er_extend M n (er_extend M C rho))))
    (eaa_filter_witness_formula p) <->
  exists d, er_order M d c /\ eaa_filtered_prefix M p rho c d k n.
Proof.
  unfold eaa_filter_witness_formula.
  rewrite (enc_bounded_exists_denote M classic A (er_extend M c (er_extend M k (er_extend M n (er_extend M C rho)))) (Var 0) _ c ltac:(enc_eval A)).
  setoid_rewrite eaa_filter_prefix_denote. reflexivity.
Qed.

Lemma eaa_filter_body_denote rho p C n k c :
  er_formula_denote M (er_extend M c (er_extend M k (er_extend M n (er_extend M C rho))))
    (eaa_filter_body p) <->
  (eaa_sum_le M k n C -> exists d, er_order M d c /\ eaa_filtered_prefix M p rho c d k n).
Proof.
  unfold eaa_filter_body. cbn [er_formula_denote].
  rewrite eaa_filter_witness_denote.
  rewrite (eaa_sum_le_denote M HM
    (er_extend M c (er_extend M k (er_extend M n (er_extend M C rho))))
    (Var 1) (Var 2) (Var 3) k n C ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  reflexivity.
Qed.

Theorem eaa_comprehension_predicate_denote rho p C n :
  er_formula_denote M (er_extend M n (er_extend M C rho)) (eaa_comprehension_predicate p) <->
  eaa_filter_stage M p rho C n.
Proof.
  unfold eaa_comprehension_predicate.
  rewrite (enc_bounded_forall_denote M A (er_extend M n (er_extend M C rho)) (Var 1) _ C ltac:(enc_eval A)).
  assert (E : forall k, er_formula_denote M
    (er_extend M k (er_extend M n (er_extend M C rho)))
    (bounded_forall (Var 2) (eaa_filter_body p)) <->
    forall c, er_order M c C -> eaa_sum_le M k n C ->
      exists d, er_order M d c /\ eaa_filtered_prefix M p rho c d k n).
  { intro k. rewrite (enc_bounded_forall_denote M A (er_extend M k (er_extend M n (er_extend M C rho))) (Var 2) _ C ltac:(enc_eval A)).
    setoid_rewrite eaa_filter_body_denote. reflexivity. }
  setoid_rewrite E. unfold eaa_filter_stage. split; intros H k c Hk Hc; apply H; assumption.
Qed.

End ComprehensionSemantics.

Print Assumptions eaa_comprehension_predicate_denote.
