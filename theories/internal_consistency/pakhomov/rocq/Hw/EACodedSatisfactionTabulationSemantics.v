(** Exact native meaning of the bounded array-selection induction predicate. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeFieldSemantics EANativeFields EAAckermannComprehensionAlgebra
  EACodedSatisfactionAssignments EACodedSatisfactionRecursionSyntax
  EACodedSatisfactionTabulationSyntax.
Unset Implicit Arguments.

Definition ecs_tabulated M p rho k n D table :=
  (forall sn, er_successor M n sn -> ean_sequence_bound M table D sn) /\
  forall i, er_order M i n -> exists value, ~ er_order M D value /\
    ean_field M table D i value /\ eaa_predicate_at M p (er_extend M value rho) k i.
Definition ecs_tabulation_stage M p rho C D n := forall k, er_order M k C ->
  eaa_sum_le M k n C -> exists table, ecs_tabulated M p rho k n D table.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_tabulation_value_denote p rho C D n k table i value :
  er_formula_denote M (er_extend M value (er_extend M i (er_extend M table
    (er_extend M k (er_extend M n (er_extend M C (er_extend M D rho)))))))
    (ecs_tabulation_value p) <->
  ~ er_order M D value /\ ean_field M table D i value /\
    eaa_predicate_at M p (er_extend M value rho) k i.
Proof.
  pose (tau := er_extend M value (er_extend M i (er_extend M table
    (er_extend M k (er_extend M n (er_extend M C (er_extend M D rho))))))). fold tau.
  unfold ecs_tabulation_value. rewrite !(er_and_denote M classic).
  change (((~ er_formula_denote M tau (le (Var 6) (Var 0))) /\
    er_formula_denote M tau (field_formula (Var 2) (Var 6) (Var 1) (Var 0)) /\
    er_formula_denote M tau (ecs_instance2 p 7 (add (Var 3) (Var 1)) (Var 0))) <->
    ~ er_order M D value /\ ean_field M table D i value /\
      eaa_predicate_at M p (er_extend M value rho) k i).
  rewrite (er_le_values M A tau (Var 6) (Var 0) D value ltac:(enc_eval A) ltac:(enc_eval A)),
    (ean_field_denote M classic A tau (Var 2) (Var 6) (Var 1) (Var 0) table D i value
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  destruct (er_binary_total M A 0 k i) as [ki Hki].
  rewrite (ecs_instance2_denote M A tau rho p 7 (add (Var 3) (Var 1)) (Var 0) ki value
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)),
    (eaa_predicate_at_value M HM p (er_extend M value rho) k i ki Hki). reflexivity.
Qed.

Lemma ecs_tabulation_prefix_denote p rho C D n k table :
  er_formula_denote M (er_extend M table (er_extend M k
    (er_extend M n (er_extend M C (er_extend M D rho))))) (ecs_tabulation_prefix p) <->
  forall i, er_order M i n -> exists value, ~ er_order M D value /\
    ean_field M table D i value /\ eaa_predicate_at M p (er_extend M value rho) k i.
Proof.
  unfold ecs_tabulation_prefix.
  pose (tau := er_extend M table (er_extend M k (er_extend M n (er_extend M C (er_extend M D rho))))). fold tau.
  rewrite (enc_bounded_forall_denote M A tau (Var 2) _ n ltac:(enc_eval A)).
  assert (E : forall i, er_formula_denote M (er_extend M i tau)
    (bounded_exists (Var 5) (ecs_tabulation_value p)) <->
    exists value, ~ er_order M D value /\ ean_field M table D i value /\
      eaa_predicate_at M p (er_extend M value rho) k i).
  { intro i. rewrite (enc_bounded_exists_denote M classic A (er_extend M i tau) (Var 5) _ D ltac:(enc_eval A)).
    split.
    - intros [v [_ H]]. exists v. exact (proj1 (ecs_tabulation_value_denote p rho C D n k table i v) H).
    - intros [v [Hv H]]. exists v. split; [now apply ecs_strict_weak|].
      apply (proj2 (ecs_tabulation_value_denote p rho C D n k table i v)). auto. }
  split; intros H i Hi; apply E, H, Hi.
Qed.

Lemma ecs_tabulation_body_denote p rho C D n k table :
  er_formula_denote M (er_extend M table (er_extend M k
    (er_extend M n (er_extend M C (er_extend M D rho))))) (ecs_tabulation_body p) <->
  ecs_tabulated M p rho k n D table.
Proof.
  unfold ecs_tabulation_body, ecs_tabulated. rewrite (er_and_denote M classic), ecs_tabulation_prefix_denote.
  apply and_iff_compat_r.
  pose (tau := er_extend M table (er_extend M k (er_extend M n (er_extend M C (er_extend M D rho))))). fold tau.
  split.
  - intros H sn Hsn. exact (proj1 (ean_sequence_bound_denote M A tau
      (Var 0) (Var 4) (succ (Var 2)) table D sn ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) H).
  - intro H. destruct (er_unary_total M A 0 n) as [sn Hsn].
    apply (proj2 (ean_sequence_bound_denote M A tau (Var 0) (Var 4) (succ (Var 2)) table D sn
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))), H, Hsn.
Qed.

Lemma ecs_tabulation_witness_denote p rho C D n k :
  er_formula_denote M (er_extend M k (er_extend M n (er_extend M C (er_extend M D rho))))
    (ecs_tabulation_witness p) <-> exists table, ecs_tabulated M p rho k n D table.
Proof.
  pose (tau := er_extend M k (er_extend M n (er_extend M C (er_extend M D rho)))). fold tau.
  destruct (er_unary_total M A 0 n) as [sn Hsn], (er_binary_total M A 1 D sn) as [length Hlength],
    (er_unary_total M A 1 length) as [capacity Hcapacity]. unfold ecs_tabulation_witness.
  rewrite (enc_bounded_exists_denote M classic A tau (exp2 (mul (Var 3) (succ (Var 1)))) _ capacity ltac:(enc_eval A)).
  split.
  - intros [table [_ H]]. exists table. exact (proj1 (ecs_tabulation_body_denote p rho C D n k table) H).
  - intros [table H]. exists table. split.
    + apply (ecs_strict_weak M classic HM).
      exact (proj1 (ean_sequence_bound_capacity M HM table D sn length capacity Hlength Hcapacity)
        (proj1 H sn Hsn)).
    + exact (proj2 (ecs_tabulation_body_denote p rho C D n k table) H).
Qed.

Theorem ecs_tabulation_predicate_denote p rho C D n :
  er_formula_denote M (er_extend M n (er_extend M C (er_extend M D rho)))
    (ecs_tabulation_predicate p) <-> ecs_tabulation_stage M p rho C D n.
Proof.
  pose (tau := er_extend M n (er_extend M C (er_extend M D rho))). fold tau.
  unfold ecs_tabulation_predicate, ecs_tabulation_stage.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ C ltac:(enc_eval A)).
  assert (E : forall k, er_formula_denote M (er_extend M k tau)
    (Imp (le (add (Var 0) (Var 1)) (Var 2)) (ecs_tabulation_witness p)) <->
    (eaa_sum_le M k n C -> exists table, ecs_tabulated M p rho k n D table)).
  { intro k. change ((er_formula_denote M (er_extend M k tau) (le (add (Var 0) (Var 1)) (Var 2)) ->
      er_formula_denote M (er_extend M k tau) (ecs_tabulation_witness p)) <->
      (eaa_sum_le M k n C -> exists table, ecs_tabulated M p rho k n D table)).
    rewrite (eaa_sum_le_denote M HM (er_extend M k tau) (Var 0) (Var 1) (Var 2) k n C
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    unfold tau.
    rewrite (ecs_tabulation_witness_denote p rho C D n k). reflexivity. }
  split; intros H k Hk; apply E, H, Hk.
Qed.

End Denotation.

Print Assumptions ecs_tabulation_predicate_denote.
