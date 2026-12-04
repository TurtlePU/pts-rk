(** Literal guarded induction for bounded arrays of values. The supplied
    relation has index in slot zero and value in slot one. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EACodedSatisfactionRecursionSyntax.
Unset Implicit Arguments.

(** Under the value binder: value, local index, array, offset, last index,
    fixed input bound, width/value bound, original predicate parameters. *)
Definition ecs_tabulation_value p :=
  And (Not (le (Var 6) (Var 0)))
    (And (field_formula (Var 2) (Var 6) (Var 1) (Var 0))
      (ecs_instance2 p 7 (add (Var 3) (Var 1)) (Var 0))).
Definition ecs_tabulation_prefix p :=
  bounded_forall (Var 2) (bounded_exists (Var 5) (ecs_tabulation_value p)).
Definition ecs_tabulation_body p :=
  And (sequence_bound_formula (Var 0) (Var 4) (succ (Var 2))) (ecs_tabulation_prefix p).
Definition ecs_tabulation_witness p :=
  bounded_exists (exp2 (mul (Var 3) (succ (Var 1)))) (ecs_tabulation_body p).
Definition ecs_tabulation_predicate p := bounded_forall (Var 1)
  (Imp (le (add (Var 0) (Var 1)) (Var 2)) (ecs_tabulation_witness p)).

Theorem ecs_tabulation_predicate_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ecs_tabulation_predicate p) = true.
Proof.
  intro Hp. pose proof (ecs_instance2_delta0 p 7 (add (Var 3) (Var 1)) (Var 0) Hp eq_refl eq_refl)
    as H. apply delta0b_correct in H as [Hw Hb]. apply delta0b_correct. split.
  - unfold ecs_tabulation_predicate, ecs_tabulation_witness, ecs_tabulation_body,
      ecs_tabulation_prefix, ecs_tabulation_value, bounded_forall, bounded_exists, And.
    cbn [formula_wf]. now rewrite Hw.
  - unfold ecs_tabulation_predicate, ecs_tabulation_witness, ecs_tabulation_body,
      ecs_tabulation_prefix, ecs_tabulation_value, And.
    repeat first [exact Hb | apply bounded_forall_bounded | apply bounded_exists_bounded
      | apply field_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq].
Qed.

Print Assumptions ecs_tabulation_predicate_delta0.
