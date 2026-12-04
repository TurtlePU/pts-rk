(** Native semantics of bounded recursion with packed value fields. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EANativeFieldSemantics EANativeFields EACodedSatisfactionAssignments
  EACodedSatisfactionRecursionSemantics EACodedSatisfactionFunctionSyntax.
Unset Implicit Arguments.

Definition ecs_function_step M p rho i table value :=
  er_formula_denote M (er_extend M i (er_extend M value (er_extend M table rho))) p.
Definition ecs_fields_agree M D n a b := forall i value, ~er_order M n i ->
  (ean_field M a D i value <-> ean_field M b D i value).
Definition ecs_function_causal M p rho D := forall i a b value, ecs_fields_agree M D i a b ->
  (ecs_function_step M p rho i a value <-> ecs_function_step M p rho i b value).
Definition ecs_function_table M p rho D n table := ean_sequence_bound M table D n /\
  forall i, ~er_order M n i -> exists value, ~er_order M D value /\
    ean_field M table D i value /\ ecs_function_step M p rho i table value.

Section Semantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_function_step_proper p rho i j table value value' :
  er_equality M i j -> er_equality M value value' ->
  (ecs_function_step M p rho i table value <-> ecs_function_step M p rho j table value').
Proof.
  intros Ei Ev. apply (er_formula_valuation_proper M A).
  intros [|[|k]]; cbn; assumption || apply er_eq_refl, A.
Qed.

Lemma ecs_function_matrix_denote p rho D n table i value :
  er_formula_denote M (er_extend M value (er_extend M i (er_extend M table (er_extend M n (er_extend M D rho)))))
    (ecs_function_matrix p) <->
  ~er_order M D value /\ ean_field M table D i value /\ ecs_function_step M p rho i table value.
Proof.
  pose (tau := er_extend M value (er_extend M i (er_extend M table (er_extend M n (er_extend M D rho))))). fold tau.
  unfold ecs_function_matrix. rewrite !(er_and_denote M classic).
  change (((~er_formula_denote M tau (le (Var 4) (Var 0))) /\
    er_formula_denote M tau (field_formula (Var 2) (Var 4) (Var 1) (Var 0)) /\
    er_formula_denote M tau (ecs_instance3 p 5 (Var 1) (Var 0) (Var 2))) <->
    ~er_order M D value /\ ean_field M table D i value /\ ecs_function_step M p rho i table value).
  rewrite (er_le_values M A tau (Var 4) (Var 0) D value ltac:(enc_eval A) ltac:(enc_eval A)),
    (ean_field_denote M classic A tau (Var 2) (Var 4) (Var 1) (Var 0) table D i value
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (ecs_instance3_denote M A tau rho p 5 (Var 1) (Var 0) (Var 2) i value table
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)). reflexivity.
Qed.

Lemma ecs_function_prefix_denote p rho D n table :
  er_formula_denote M (er_extend M table (er_extend M n (er_extend M D rho))) (ecs_function_prefix p) <->
  forall i, ~er_order M n i -> exists value, ~er_order M D value /\
    ean_field M table D i value /\ ecs_function_step M p rho i table value.
Proof.
  pose (tau := er_extend M table (er_extend M n (er_extend M D rho))). fold tau.
  unfold ecs_function_prefix.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ n ltac:(enc_eval A)).
  assert (E : forall i, er_formula_denote M (er_extend M i tau)
    (Imp (Not (le (Var 2) (Var 0))) (bounded_exists (Var 3) (ecs_function_matrix p))) <->
    (~er_order M n i -> exists value, ~er_order M D value /\
      ean_field M table D i value /\ ecs_function_step M p rho i table value)).
  { intro i. change (((~er_formula_denote M (er_extend M i tau) (le (Var 2) (Var 0))) ->
      er_formula_denote M (er_extend M i tau) (bounded_exists (Var 3) (ecs_function_matrix p))) <->
      (~er_order M n i -> exists value, ~er_order M D value /\
        ean_field M table D i value /\ ecs_function_step M p rho i table value)).
    rewrite (er_le_values M A (er_extend M i tau) (Var 2) (Var 0) n i ltac:(enc_eval A) ltac:(enc_eval A)),
      (enc_bounded_exists_denote M classic A (er_extend M i tau) (Var 3) _ D ltac:(enc_eval A)).
    split.
    - intros H Hi. destruct (H Hi) as [v [_ Hv]]. exists v.
      exact (proj1 (ecs_function_matrix_denote p rho D n table i v) Hv).
    - intros H Hi. destruct (H Hi) as [v [Hv HR]]. exists v. split; [now apply ecs_strict_weak|].
      apply (proj2 (ecs_function_matrix_denote p rho D n table i v)). auto. }
  split.
  - intros H i Hi. apply (proj1 (E i)); [apply H; now apply ecs_strict_weak|exact Hi].
  - intros H i _. apply (proj2 (E i)), H.
Qed.

Lemma ecs_function_body_denote p rho D n table :
  er_formula_denote M (er_extend M table (er_extend M n (er_extend M D rho))) (ecs_function_body p) <->
  ecs_function_table M p rho D n table.
Proof.
  unfold ecs_function_body, ecs_function_table. rewrite (er_and_denote M classic), ecs_function_prefix_denote.
  rewrite (ean_sequence_bound_denote M A (er_extend M table (er_extend M n (er_extend M D rho)))
    (Var 0) (Var 2) (Var 1) table D n ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity.
Qed.

Theorem ecs_function_predicate_denote p rho D n :
  er_formula_denote M (er_extend M n (er_extend M D rho)) (ecs_function_predicate p) <->
  exists table, ecs_function_table M p rho D n table.
Proof.
  destruct (er_binary_total M A 1 D n) as [length Hlength],
    (er_unary_total M A 1 length) as [capacity Hcapacity]. unfold ecs_function_predicate.
  rewrite (enc_bounded_exists_denote M classic A (er_extend M n (er_extend M D rho))
    (exp2 (mul (Var 1) (Var 0))) _ capacity ltac:(enc_eval A)). split.
  - intros [table [_ H]]. exists table. exact (proj1 (ecs_function_body_denote p rho D n table) H).
  - intros [table H]. exists table. split.
    + apply (ecs_strict_weak M classic HM).
      exact (proj1 (ean_sequence_bound_capacity M HM table D n length capacity Hlength Hcapacity) (proj1 H)).
    + exact (proj2 (ecs_function_body_denote p rho D n table) H).
Qed.

Theorem ecs_function_update_denote p rho D n table i v :
  ecs_bit_step M (ecs_function_update p) (er_extend M n (er_extend M table (er_extend M D rho))) i v <->
  ((~er_order M n i /\ ean_field M table D i v) \/
    (er_equality M i n /\ ecs_function_step M p rho i table v)).
Proof.
  pose (tau := er_extend M i (er_extend M v (er_extend M n (er_extend M table (er_extend M D rho))))).
  unfold ecs_bit_step, ecs_function_update. fold tau.
  rewrite (er_or_denote M classic), !(er_and_denote M classic).
  change ((((~er_formula_denote M tau (le (Var 2) (Var 0))) /\
    er_formula_denote M tau (field_formula (Var 3) (Var 4) (Var 0) (Var 1))) \/
    (er_formula_denote M tau (Eq (Var 0) (Var 2)) /\
    er_formula_denote M tau (ecs_instance3 p 5 (Var 0) (Var 1) (Var 3)))) <->
    ((~er_order M n i /\ ean_field M table D i v) \/
      (er_equality M i n /\ ecs_function_step M p rho i table v))).
  rewrite (er_le_values M A tau (Var 2) (Var 0) n i ltac:(enc_eval A) ltac:(enc_eval A)),
    (ean_field_denote M classic A tau (Var 3) (Var 4) (Var 0) (Var 1) table D i v
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_eq_values M A tau (Var 0) (Var 2) i n ltac:(enc_eval A) ltac:(enc_eval A)),
    (ecs_instance3_denote M A tau rho p 5 (Var 0) (Var 1) (Var 3) i v table
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)). reflexivity.
Qed.

End Semantics.

Print Assumptions ecs_function_predicate_denote.
Print Assumptions ecs_function_update_denote.
