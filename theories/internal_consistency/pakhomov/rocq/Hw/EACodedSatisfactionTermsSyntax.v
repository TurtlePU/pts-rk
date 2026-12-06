(** A bounded total completion of the literal term-row relation. Zero is
    selected only when the row has no value witness. Later typed-term
    totality rules out this branch on every valid input. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EACodedSatisfactionRowsSyntax.
Unset Implicit Arguments.

(** Under assignment/code binders: assignment, code, flat index, value,
    previous values table, code bound, D, slots, stride, tower parameters. *)
Definition ecs_term_candidate_slots j := match j with
  | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 8
  | 7 => 4 | 8 => 9 | 9 => 10 | 10 => 11 | 11 => 12 | _ => S j
  end.
Definition ecs_term_candidate_row := ren ecs_term_candidate_slots ecs_term_row_template.
Definition ecs_term_candidate_template :=
  bounded_exists (Var 3) (bounded_exists (Var 7)
    (And (Not (le (Var 8) (Var 0)))
      (And (Eq (Var 2) (ecs_address_term (Var 8) (Var 1) (Var 0))) ecs_term_candidate_row))).
Definition ecs_term_test_slots j := match j with 0 => 1 | 1 => 0 | _ => S j end.
Definition ecs_term_candidate_test := ren ecs_term_test_slots ecs_term_candidate_template.
Definition ecs_term_choice_template := Or ecs_term_candidate_template
  (And (Eq (Var 1) zero) (Not (bounded_exists (Var 4) ecs_term_candidate_test))).

Theorem ecs_term_candidate_delta0 : delta0b TEA ecs_term_candidate_template = true.
Proof.
  pose proof (proj1 (delta0b_correct TEA ecs_term_row_template) ecs_term_row_delta0) as [Hw Hb].
  assert (Hrow : formula_wf TEA ecs_term_candidate_row = true) by
    (unfold ecs_term_candidate_row; now rewrite formula_wf_ren).
  assert (Hbrow : bounded ecs_term_candidate_row) by (apply bounded_ren, Hb).
  apply delta0b_correct. split.
  - unfold ecs_term_candidate_template, bounded_exists, And. cbn [formula_wf]. now rewrite Hrow.
  - unfold ecs_term_candidate_template, And. apply bounded_exists_bounded, bounded_exists_bounded.
    repeat first [exact Hbrow | apply B_Not | apply B_Imp | apply B_Rel2 | apply B_Eq].
Qed.
Theorem ecs_term_candidate_scoped : scoped 11 ecs_term_candidate_template = true.
Proof.
  assert (Hrow : scoped 13 ecs_term_candidate_row = true).
  { apply (scoped_ren 12 13); [|exact ecs_term_row_scoped].
    intros [|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]] H; cbn; lia. }
  unfold ecs_term_candidate_template, bounded_exists, And. cbn [scoped]. now rewrite Hrow.
Qed.
Theorem ecs_term_choice_delta0 : delta0b TEA ecs_term_choice_template = true.
Proof.
  pose proof (proj1 (delta0b_correct TEA ecs_term_candidate_template) ecs_term_candidate_delta0) as [Hw Hb].
  assert (Htest : formula_wf TEA ecs_term_candidate_test = true) by
    (unfold ecs_term_candidate_test; now rewrite formula_wf_ren).
  assert (Hbtest : bounded ecs_term_candidate_test) by (apply bounded_ren, Hb).
  apply delta0b_correct. split.
  - change ((formula_wf TEA ecs_term_candidate_template &&
      (true && (true && formula_wf TEA ecs_term_candidate_test))) = true). now rewrite Hw, Htest.
  - unfold ecs_term_choice_template, Or, And.
    repeat first [exact Hb | exact Hbtest | apply bounded_exists_bounded | apply B_Imp | apply B_Not | apply B_Eq].
Qed.
Theorem ecs_term_choice_scoped : scoped 11 ecs_term_choice_template = true.
Proof.
  assert (Htest : scoped 12 ecs_term_candidate_test = true).
  { apply (scoped_ren 11 12); [|exact ecs_term_candidate_scoped].
    intros [|[|j]] H; cbn; lia. }
  change ((scoped 11 ecs_term_candidate_template && (true && (true && scoped 12 ecs_term_candidate_test))) = true).
  now rewrite ecs_term_candidate_scoped, Htest.
Qed.

Print Assumptions ecs_term_candidate_delta0.
Print Assumptions ecs_term_candidate_scoped.
Print Assumptions ecs_term_choice_delta0.
Print Assumptions ecs_term_choice_scoped.
