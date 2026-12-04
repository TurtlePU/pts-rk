(** Fixed Delta0 predicates for packed bounded assignments. The slot count
    is an object-model value, and every value stored in a live slot is < D. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas.
Unset Implicit Arguments.

Definition ecs_lift2 t := ren_term S (ren_term S t).
Definition ecs_assignment_formula a D n :=
  And (sequence_bound_formula a D n)
    (bounded_forall n
      (Imp (Not (le (ren_term S n) (Var 0)))
        (bounded_exists (ren_term S D)
          (And (Not (le (ecs_lift2 D) (Var 0)))
            (field_formula (ecs_lift2 a) (ecs_lift2 D) (Var 1) (Var 0)))))).
Definition ecs_assignment_template := ecs_assignment_formula (Var 0) (Var 1) (Var 2).
Definition ecs_read_formula a D n i v :=
  And (ecs_assignment_formula a D n)
    (And (Not (le n i)) (field_formula a D i v)).
Definition ecs_read_template := ecs_read_formula (Var 0) (Var 1) (Var 2) (Var 3) (Var 4).

Theorem ecs_assignment_bounded a D n : bounded (ecs_assignment_formula a D n).
Proof.
  apply arithmetic_bounded_and; [apply sequence_bound_formula_bounded|].
  apply bounded_forall_bounded, B_Imp; [apply B_Not, B_Rel2|].
  apply bounded_exists_bounded, arithmetic_bounded_and;
    [apply B_Not, B_Rel2|apply field_formula_bounded].
Qed.
Theorem ecs_assignment_language a D n :
  term_wf TEA a = true -> term_wf TEA D = true -> term_wf TEA n = true ->
  formula_wf TEA (ecs_assignment_formula a D n) = true.
Proof.
  intros Ha HD Hn. unfold ecs_assignment_formula. cbn [And formula_wf].
  rewrite sequence_bound_formula_language by assumption.
  rewrite bounded_forall_language; [reflexivity|exact Hn|]. cbn [formula_wf le].
  rewrite term_wf_ren, Hn. cbn [andb]. apply bounded_exists_language;
    [now rewrite term_wf_ren|]. cbn [formula_wf And le]. unfold ecs_lift2.
  rewrite !term_wf_ren, HD. cbn [andb].
  apply field_formula_language; rewrite ?term_wf_ren; assumption || reflexivity.
Qed.
Theorem ecs_assignment_delta0 a D n :
  term_wf TEA a = true -> term_wf TEA D = true -> term_wf TEA n = true ->
  delta0b TEA (ecs_assignment_formula a D n) = true.
Proof. intros Ha HD Hn. apply delta0b_correct. split;
  [now apply ecs_assignment_language|apply ecs_assignment_bounded]. Qed.
Theorem ecs_assignment_scoped k a D n :
  scoped_term k a = true -> scoped_term k D = true -> scoped_term k n = true ->
  scoped k (ecs_assignment_formula a D n) = true.
Proof.
  intros Ha HD Hn. unfold ecs_assignment_formula. cbn [And scoped].
  rewrite sequence_bound_formula_scoped by assumption.
  rewrite bounded_forall_scoped; [reflexivity|exact Hn|]. cbn [scoped le scoped_term].
  rewrite arithmetic_scoped_lift, Hn. cbn [andb]. apply bounded_exists_scoped;
    [now rewrite arithmetic_scoped_lift|]. cbn [And scoped le scoped_term].
  unfold ecs_lift2. rewrite !arithmetic_scoped_lift, HD. cbn [andb].
  apply field_formula_scoped; repeat rewrite arithmetic_scoped_lift; assumption || reflexivity.
Qed.
Theorem ecs_assignment_ren f a D n : ren f (ecs_assignment_formula a D n) =
  ecs_assignment_formula (ren_term f a) (ren_term f D) (ren_term f n).
Proof.
  unfold ecs_assignment_formula, ecs_lift2. cbn [ren And].
  rewrite bounded_forall_ren. cbn [ren]. rewrite bounded_exists_ren.
  cbn [ren And]. rewrite field_formula_ren.
  cbn [sequence_bound_formula le exp2 mul ren ren_term up_ren].
  repeat rewrite arithmetic_ren_lift.
  reflexivity.
Qed.
Theorem ecs_assignment_subst sigma a D n : subst sigma (ecs_assignment_formula a D n) =
  ecs_assignment_formula (subst_term sigma a) (subst_term sigma D) (subst_term sigma n).
Proof.
  unfold ecs_assignment_formula, ecs_lift2. cbn [subst And].
  rewrite bounded_forall_subst. cbn [subst]. rewrite bounded_exists_subst.
  cbn [subst And]. rewrite field_formula_subst.
  cbn [sequence_bound_formula le exp2 mul subst subst_term up_subst].
  repeat rewrite arithmetic_subst_lift.
  reflexivity.
Qed.

Theorem ecs_assignment_template_delta0 : delta0b TEA ecs_assignment_template = true.
Proof. reflexivity. Qed.
Theorem ecs_assignment_template_scoped : scoped 3 ecs_assignment_template = true.
Proof. reflexivity. Qed.
Theorem ecs_read_template_delta0 : delta0b TEA ecs_read_template = true.
Proof. reflexivity. Qed.
Theorem ecs_read_template_scoped : scoped 5 ecs_read_template = true.
Proof. reflexivity. Qed.

Print Assumptions ecs_assignment_delta0.
Print Assumptions ecs_assignment_scoped.
Print Assumptions ecs_assignment_ren.
Print Assumptions ecs_assignment_subst.
