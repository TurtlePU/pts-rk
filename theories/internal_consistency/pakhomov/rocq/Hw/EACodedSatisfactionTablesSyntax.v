(** One fixed Delta0 bit recurrence for the row-major H truth table.
    Free slots: bit index, truth table, code bound, domain bound, row stride,
    term-value table. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EACodedSatisfactionRowsSyntax.
Unset Implicit Arguments.

Definition ecs_truth_step_slots j := match j with
  | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 7 | 6 => 3 | _ => S j
  end.
Definition ecs_truth_step_row := ren ecs_truth_step_slots ecs_truth_row_template.
Definition ecs_truth_step_template :=
  bounded_exists (Var 2) (bounded_exists (Var 5)
    (And (Not (le (Var 6) (Var 0)))
      (And (Eq (Var 2) (ecs_address_term (Var 6) (Var 1) (Var 0)))
        ecs_truth_step_row))).

Theorem ecs_truth_step_delta0 : delta0b TEA ecs_truth_step_template = true.
Proof.
  pose proof (proj1 (delta0b_correct TEA ecs_truth_row_template) ecs_truth_row_delta0) as [Hw Hb].
  assert (Hrow : formula_wf TEA ecs_truth_step_row = true).
  { unfold ecs_truth_step_row. now rewrite formula_wf_ren. }
  assert (Hbrow : bounded ecs_truth_step_row) by (apply bounded_ren, Hb).
  apply delta0b_correct. split.
  - unfold ecs_truth_step_template, bounded_exists, And. cbn [formula_wf]. now rewrite Hrow.
  - unfold ecs_truth_step_template, And. apply bounded_exists_bounded, bounded_exists_bounded.
    repeat first [exact Hbrow | apply B_Not | apply B_Imp | apply B_Rel2 | apply B_Eq].
Qed.
Theorem ecs_truth_step_scoped : scoped 6 ecs_truth_step_template = true.
Proof.
  assert (Hrow : scoped 8 ecs_truth_step_row = true).
  { apply (scoped_ren 7 8); [|exact ecs_truth_row_scoped].
    intros [|[|[|[|[|[|[|j]]]]]]] H; cbn; lia. }
  unfold ecs_truth_step_template, bounded_exists, And. cbn [scoped]. now rewrite Hrow.
Qed.

Print Assumptions ecs_truth_step_delta0.
Print Assumptions ecs_truth_step_scoped.
