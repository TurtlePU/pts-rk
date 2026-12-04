(** The actual Delta0 induction predicate for a bounded causal bit table.
    A step formula has index and table in slots zero and one; all remaining
    free variables are parameters. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAHilbertSubstitution EARelationalSemantics EAAckermannSyntax.
Unset Implicit Arguments.

Definition ecs_instance2 p shift index table :=
  subst (fun j => match j with
    | 0 => index | 1 => table | S (S k) => Var (shift+k)
    end) p.

Lemma ecs_instance2_delta0 p shift index table : delta0b TEA p = true ->
  term_wf TEA index = true -> term_wf TEA table = true ->
  delta0b TEA (ecs_instance2 p shift index table) = true.
Proof.
  intros Hp Hi Ht. apply ea_delta0_substitution;
    [intros [|[|j]]; cbn; assumption || reflexivity|exact Hp].
Qed.

Lemma ecs_instance2_scoped p shift k index table : scoped (S (S k)) p = true ->
  scoped_term (shift+k) index = true -> scoped_term (shift+k) table = true ->
  scoped (shift+k) (ecs_instance2 p shift index table) = true.
Proof.
  intros Hp Hi Ht. apply scoped_subst with (n := S (S k)); [|exact Hp].
  intros [|[|j]] Hj; [exact Hi|exact Ht|]. cbn. apply Nat.ltb_lt. lia.
Qed.

Lemma ecs_instance2_denote M (A : er_algebra M) rho tau p shift ti tt i t :
  er_term_denote M rho ti i -> er_term_denote M rho tt t ->
  (forall j, er_equality M (rho (shift+j)) (tau j)) ->
  (er_formula_denote M rho (ecs_instance2 p shift ti tt) <->
   er_formula_denote M (er_extend M i (er_extend M t tau)) p).
Proof.
  intros Hi Ht E. apply (er_formula_denote_subst M A).
  intros [|[|j]]; cbn [er_extend]; assumption || apply E.
Qed.

Definition ecs_recursion_matrix p :=
  Imp (Not (le (Var 2) (Var 0)))
    (Iff (eaa_member_formula (Var 0) (Var 1))
      (ecs_instance2 p 3 (Var 0) (Var 1))).
Definition ecs_recursion_body p :=
  And (Not (le (exp2 (Var 1)) (Var 0)))
    (bounded_forall (Var 1) (ecs_recursion_matrix p)).
Definition ecs_recursion_predicate p :=
  bounded_exists (exp2 (Var 0)) (ecs_recursion_body p).

(** A successor table retains all lower bits and selects just the new bit.
    Environment: inspected bit, stage, previous table, parameters. *)
Definition ecs_recursion_update p :=
  Or (And (Not (le (Var 1) (Var 0))) (eaa_member_formula (Var 0) (Var 2)))
    (And (Eq (Var 0) (Var 1)) (ecs_instance2 p 3 (Var 1) (Var 2))).

Lemma ecs_recursion_predicate_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ecs_recursion_predicate p) = true.
Proof.
  intro Hp. pose proof (ecs_instance2_delta0 p 3 (Var 0) (Var 1) Hp eq_refl eq_refl) as H.
  apply delta0b_correct in H as [Hw Hb]. apply delta0b_correct. split.
  - unfold ecs_recursion_predicate, ecs_recursion_body, ecs_recursion_matrix,
      bounded_exists, bounded_forall, Iff, And.
    cbn [formula_wf]. now rewrite Hw.
  - unfold ecs_recursion_predicate, ecs_recursion_body, ecs_recursion_matrix, Iff, And.
    repeat first [exact Hb | apply bounded_exists_bounded | apply bounded_forall_bounded
      | apply bit_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq].
Qed.

Lemma ecs_recursion_update_delta0 p : delta0b TEA p = true ->
  delta0b TEA (ecs_recursion_update p) = true.
Proof.
  intro Hp. pose proof (ecs_instance2_delta0 p 3 (Var 1) (Var 2) Hp eq_refl eq_refl) as H.
  apply delta0b_correct in H as [Hw Hb]. apply delta0b_correct. split.
  - change ((true && formula_wf TEA (ecs_instance2 p 3 (Var 1) (Var 2))) = true).
    now rewrite Hw.
  - unfold ecs_recursion_update, Or, And.
    repeat first [exact Hb | apply bit_formula_bounded | apply B_Imp | apply B_Not | apply B_Rel2 | apply B_Eq].
Qed.

Print Assumptions ecs_recursion_predicate_delta0.
Print Assumptions ecs_recursion_update_delta0.
