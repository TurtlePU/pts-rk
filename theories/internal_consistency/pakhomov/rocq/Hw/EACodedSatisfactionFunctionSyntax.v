(** Actual Delta0 predicates for bounded recursion with packed values.
    A source relation has index, selected value, and previous table in its
    first three slots. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAHilbertSubstitution EARelationalSemantics.
Unset Implicit Arguments.

Definition ecs_instance3 p shift index value table := subst
  (fun j => match j with 0 => index | 1 => value | 2 => table | S (S (S k)) => Var (shift+k) end) p.

Lemma ecs_instance3_delta0 p shift index value table : delta0b TEA p = true ->
  term_wf TEA index = true -> term_wf TEA value = true -> term_wf TEA table = true ->
  delta0b TEA (ecs_instance3 p shift index value table) = true.
Proof.
  intros Hp Hi Hv Ht. apply ea_delta0_substitution;
    [intros [|[|[|j]]]; cbn; assumption || reflexivity|exact Hp].
Qed.
Lemma ecs_instance3_scoped p shift k index value table : scoped (3+k) p = true ->
  scoped_term (shift+k) index = true -> scoped_term (shift+k) value = true ->
  scoped_term (shift+k) table = true -> scoped (shift+k) (ecs_instance3 p shift index value table) = true.
Proof.
  intros Hp Hi Hv Ht. apply scoped_subst with (n := 3+k); [|exact Hp].
  intros [|[|[|j]]] Hj; [exact Hi|exact Hv|exact Ht|]. cbn. apply Nat.ltb_lt. lia.
Qed.
Lemma ecs_instance3_denote M (A : er_algebra M) rho tau p shift ti tv tt i v t :
  er_term_denote M rho ti i -> er_term_denote M rho tv v -> er_term_denote M rho tt t ->
  (forall j, er_equality M (rho (shift+j)) (tau j)) ->
  (er_formula_denote M rho (ecs_instance3 p shift ti tv tt) <->
   er_formula_denote M (er_extend M i (er_extend M v (er_extend M t tau))) p).
Proof.
  intros Hi Hv Ht E. apply (er_formula_denote_subst M A).
  intros [|[|[|j]]]; cbn [er_extend]; assumption || apply E.
Qed.

Definition ecs_function_matrix p :=
  And (Not (le (Var 4) (Var 0)))
    (And (field_formula (Var 2) (Var 4) (Var 1) (Var 0))
      (ecs_instance3 p 5 (Var 1) (Var 0) (Var 2))).
Definition ecs_function_prefix p := bounded_forall (Var 1)
  (Imp (Not (le (Var 2) (Var 0))) (bounded_exists (Var 3) (ecs_function_matrix p))).
Definition ecs_function_body p :=
  And (sequence_bound_formula (Var 0) (Var 2) (Var 1)) (ecs_function_prefix p).
Definition ecs_function_predicate p := bounded_exists (exp2 (mul (Var 1) (Var 0))) (ecs_function_body p).

Definition ecs_function_update p :=
  Or (And (Not (le (Var 2) (Var 0))) (field_formula (Var 3) (Var 4) (Var 0) (Var 1)))
    (And (Eq (Var 0) (Var 2)) (ecs_instance3 p 5 (Var 0) (Var 1) (Var 3))).

Theorem ecs_function_predicate_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ecs_function_predicate p) = true.
Proof.
  intro Hp. pose proof (ecs_instance3_delta0 p 5 (Var 1) (Var 0) (Var 2) Hp eq_refl eq_refl eq_refl)
    as H. apply delta0b_correct in H as [Hw Hb]. apply delta0b_correct. split.
  - unfold ecs_function_predicate, ecs_function_body, ecs_function_prefix, ecs_function_matrix,
      bounded_exists, bounded_forall, And. cbn [formula_wf]. now rewrite Hw.
  - unfold ecs_function_predicate, ecs_function_body, ecs_function_prefix, ecs_function_matrix, And.
    repeat first [exact Hb | apply bounded_exists_bounded | apply bounded_forall_bounded
      | apply field_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq].
Qed.
Theorem ecs_function_update_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ecs_function_update p) = true.
Proof.
  intro Hp. pose proof (ecs_instance3_delta0 p 5 (Var 0) (Var 1) (Var 3) Hp eq_refl eq_refl eq_refl)
    as H. apply delta0b_correct in H as [Hw Hb]. apply delta0b_correct. split.
  - unfold ecs_function_update, Or, And. cbn [formula_wf]. now rewrite Hw.
  - unfold ecs_function_update, Or, And.
    repeat first [exact Hb | apply field_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq].
Qed.

Print Assumptions ecs_function_predicate_delta0.
Print Assumptions ecs_function_update_delta0.
