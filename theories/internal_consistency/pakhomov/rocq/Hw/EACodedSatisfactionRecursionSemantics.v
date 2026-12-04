(** Native meaning of the literal bounded-recursion predicate. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax
  EANativeEvalTactics EANativeOrder EAAckermannSyntax EAAckermannBits
  EACodedSatisfactionAssignments EACodedSatisfactionRecursionSyntax.
Unset Implicit Arguments.

Definition ecs_bit_step M p rho i table :=
  er_formula_denote M (er_extend M i (er_extend M table rho)) p.
Definition ecs_bits_agree M n a b := forall i, ~ er_order M n i ->
  (eaa_member M i a <-> eaa_member M i b).
Definition ecs_causal M p rho := forall i a b, ecs_bits_agree M i a b ->
  (ecs_bit_step M p rho i a <-> ecs_bit_step M p rho i b).
Definition ecs_recursion M p rho n table :=
  enc_exp_fits M table n /\ forall i, ~ er_order M n i ->
    (eaa_member M i table <-> ecs_bit_step M p rho i table).

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma ecs_bit_step_proper p rho i j a b : er_equality M i j -> er_equality M a b ->
  (ecs_bit_step M p rho i a <-> ecs_bit_step M p rho j b).
Proof.
  intros Ei Ea. apply (er_formula_valuation_proper M A).
  intros [|[|k]]; cbn; assumption || apply er_eq_refl, A.
Qed.

Lemma ecs_recursion_matrix_denote p rho n t i :
  er_formula_denote M (er_extend M i (er_extend M t (er_extend M n rho)))
    (ecs_recursion_matrix p) <->
  (~ er_order M n i -> (eaa_member M i t <-> ecs_bit_step M p rho i t)).
Proof.
  pose (tau := er_extend M i (er_extend M t (er_extend M n rho))). fold tau.
  unfold ecs_recursion_matrix. change
    (((~ er_formula_denote M tau (le (Var 2) (Var 0))) ->
      er_formula_denote M tau (Iff (eaa_member_formula (Var 0) (Var 1))
        (ecs_instance2 p 3 (Var 0) (Var 1)))) <->
      (~ er_order M n i -> (eaa_member M i t <-> ecs_bit_step M p rho i t))).
  rewrite (er_le_values M A tau (Var 2) (Var 0) n i ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_iff_denote M classic),
    (eaa_member_denote M classic HM tau (Var 0) (Var 1) i t ltac:(enc_eval A) ltac:(enc_eval A)),
    (ecs_instance2_denote M A tau rho p 3 (Var 0) (Var 1) i t
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)).
  reflexivity.
Qed.

Lemma ecs_recursion_body_denote p rho n t :
  er_formula_denote M (er_extend M t (er_extend M n rho)) (ecs_recursion_body p) <->
  ecs_recursion M p rho n t.
Proof.
  unfold ecs_recursion_body, ecs_recursion. rewrite (er_and_denote M classic).
  rewrite (enc_exp_fits_denote M A (er_extend M t (er_extend M n rho))
    (Var 0) (Var 1) t n ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A (er_extend M t (er_extend M n rho))
      (Var 1) _ n ltac:(enc_eval A)).
  setoid_rewrite ecs_recursion_matrix_denote. split.
  - intros [Ht H]. split; [exact Ht|]. intros i Hi. apply H; [now apply ecs_strict_weak|exact Hi].
  - intros [Ht H]. split; [exact Ht|]. intros i _ Hi. exact (H i Hi).
Qed.

Theorem ecs_recursion_predicate_denote p rho n :
  er_formula_denote M (er_extend M n rho) (ecs_recursion_predicate p) <->
  exists t, ecs_recursion M p rho n t.
Proof.
  destruct (er_unary_total M A 1 n) as [e He]. unfold ecs_recursion_predicate.
  rewrite (enc_bounded_exists_denote M classic A (er_extend M n rho) (exp2 (Var 0)) _ e
    ltac:(enc_eval A)). setoid_rewrite ecs_recursion_body_denote. split.
  - intros [t [_ H]]. now exists t.
  - intros [t H]. exists t. split; [|exact H].
    apply (ecs_strict_weak M classic HM t e). exact (proj1 H e He).
Qed.

Theorem ecs_recursion_update_denote p rho n t i :
  er_formula_denote M (er_extend M i (er_extend M n (er_extend M t rho)))
    (ecs_recursion_update p) <->
  ((~ er_order M n i /\ eaa_member M i t) \/
    (er_equality M i n /\ ecs_bit_step M p rho n t)).
Proof.
  pose (tau := er_extend M i (er_extend M n (er_extend M t rho))). fold tau.
  unfold ecs_recursion_update. rewrite (er_or_denote M classic), !(er_and_denote M classic).
  change (((~ er_formula_denote M tau (le (Var 1) (Var 0))) /\
    er_formula_denote M tau (eaa_member_formula (Var 0) (Var 2))) \/
    (er_formula_denote M tau (Eq (Var 0) (Var 1)) /\
    er_formula_denote M tau (ecs_instance2 p 3 (Var 1) (Var 2))) <->
      ((~ er_order M n i /\ eaa_member M i t) \/
        (er_equality M i n /\ ecs_bit_step M p rho n t))).
  rewrite (er_le_values M A tau (Var 1) (Var 0) n i ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM tau (Var 0) (Var 2) i t ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_eq_values M A tau (Var 0) (Var 1) i n ltac:(enc_eval A) ltac:(enc_eval A)),
    (ecs_instance2_denote M A tau rho p 3 (Var 1) (Var 2) n t
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(intro j; apply er_eq_refl, A)).
  reflexivity.
Qed.

End Denotation.

Print Assumptions ecs_recursion_predicate_denote.
Print Assumptions ecs_recursion_update_denote.
