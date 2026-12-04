(** Local numeric truth clauses. Constructor tests are the literal frozen
    syntax graphs, including on nonstandard numerical codes. Every child
    has its actual H grammar guard and is smaller than the current code. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAAckermannSyntax EAAckermannVBarSyntax EAProofSyntaxHConstructors EAProofSyntaxH
  EACodedSatisfactionTruncationSyntax.
Unset Implicit Arguments.

Definition ecs_lift k t := ren_term (fun i => k+i) t.
Definition ecs_address_term stride code assignment := add (mul code stride) assignment.
Definition ecs_value_formula table D stride code assignment value :=
  field_formula table D (ecs_address_term stride code assignment) value.
Definition ecs_truth_formula table stride code assignment :=
  eaa_member_formula (ecs_address_term stride code assignment) table.

Definition ecs_typed_unary_formula (term_child : bool) (constructor : term -> term -> formula) child output :=
  And (constructor child output) (eap_h_diagram_formula term_child child).
Definition ecs_typed_binary_formula (term_children : bool) (constructor : term -> term -> term -> formula) a b output :=
  And (constructor a b output)
    (And (eap_h_diagram_formula term_children a) (eap_h_diagram_formula term_children b)).

Definition ecs_atomic_truth_formula (membership : bool) cap D stride values code assignment :=
  bounded_exists cap (bounded_exists (ecs_lift 1 cap)
    (bounded_exists (ecs_lift 2 D) (bounded_exists (ecs_lift 3 D)
      (And (Not (le (ecs_lift 4 code) (Var 3)))
        (And (Not (le (ecs_lift 4 code) (Var 2)))
          (And (ecs_typed_binary_formula true (if membership then eap_h_mem_formula else eap_h_eq_formula)
              (Var 3) (Var 2) (ecs_lift 4 code))
            (And (Not (le (ecs_lift 4 D) (Var 1)))
              (And (Not (le (ecs_lift 4 D) (Var 0)))
                (And (ecs_value_formula (ecs_lift 4 values) (ecs_lift 4 D) (ecs_lift 4 stride)
                    (Var 3) (ecs_lift 4 assignment) (Var 1))
                  (And (ecs_value_formula (ecs_lift 4 values) (ecs_lift 4 D) (ecs_lift 4 stride)
                      (Var 2) (ecs_lift 4 assignment) (Var 0))
                    (if membership then eaa_member_formula (Var 1) (Var 0)
                     else Eq (Var 1) (Var 0)))))))))))).

Definition ecs_imp_truth_formula cap stride truths code assignment :=
  bounded_exists cap (bounded_exists (ecs_lift 1 cap)
    (And (Not (le (ecs_lift 2 code) (Var 1)))
      (And (Not (le (ecs_lift 2 code) (Var 0)))
        (And (ecs_typed_binary_formula false eap_h_imp_formula (Var 1) (Var 0) (ecs_lift 2 code))
          (Imp (ecs_truth_formula (ecs_lift 2 truths) (ecs_lift 2 stride) (Var 1) (ecs_lift 2 assignment))
            (ecs_truth_formula (ecs_lift 2 truths) (ecs_lift 2 stride) (Var 0) (ecs_lift 2 assignment))))))).
Definition ecs_not_truth_formula cap stride truths code assignment :=
  bounded_exists cap
    (And (Not (le (ecs_lift 1 code) (Var 0)))
      (And (ecs_typed_unary_formula false eap_h_not_formula (Var 0) (ecs_lift 1 code))
        (Not (ecs_truth_formula (ecs_lift 1 truths) (ecs_lift 1 stride) (Var 0) (ecs_lift 1 assignment))))).
Definition ecs_all_truth_formula cap D stride truths code assignment :=
  bounded_exists cap
    (And (Not (le (ecs_lift 1 code) (Var 0)))
      (And (ecs_typed_unary_formula false eap_h_all_formula (Var 0) (ecs_lift 1 code))
        (bounded_forall (ecs_lift 1 D)
          (Imp (Not (le (ecs_lift 2 D) (Var 0)))
            (bounded_exists (ecs_lift 2 stride)
              (And (Not (le (ecs_lift 3 stride) (Var 0)))
                (And (ecs_truncated_push_formula (ecs_lift 3 assignment) (ecs_lift 3 D)
                    (ecs_lift 3 stride) (Var 1) (Var 0))
                  (ecs_truth_formula (ecs_lift 3 truths) (ecs_lift 3 stride) (Var 2) (Var 0))))))))).

Definition ecs_truth_row_formula cap D stride values truths code assignment :=
  Or (ecs_atomic_truth_formula false cap D stride values code assignment)
    (Or (ecs_atomic_truth_formula true cap D stride values code assignment)
      (Or (ecs_imp_truth_formula cap stride truths code assignment)
        (Or (ecs_not_truth_formula cap stride truths code assignment)
          (ecs_all_truth_formula cap D stride truths code assignment)))).

(** Free slots: assignment, code, code bound, D, assignment-code bound,
    term-value table, truth-bit table. Slot zero is the row's bit index. *)
Definition ecs_truth_row_template := ecs_truth_row_formula
  (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 1) (Var 0).

Definition ecs_var_value_formula cap D slots code assignment value := bounded_exists cap
  (And (Not (le (ecs_lift 1 slots) (Var 0)))
    (And (eap_h_var_formula (Var 0) (ecs_lift 1 code))
      (field_formula (ecs_lift 1 assignment) (ecs_lift 1 D) (Var 0) (ecs_lift 1 value)))).
Definition ecs_vh_value_formula cap D stride values c w n B code assignment value :=
  bounded_exists cap (bounded_exists (ecs_lift 1 D)
    (And (Not (le (ecs_lift 2 code) (Var 1)))
      (And (Not (le (ecs_lift 2 D) (Var 0)))
        (And (ecs_typed_unary_formula true eap_h_vh_formula (Var 1) (ecs_lift 2 code))
          (And (ecs_value_formula (ecs_lift 2 values) (ecs_lift 2 D) (ecs_lift 2 stride)
              (Var 1) (ecs_lift 2 assignment) (Var 0))
            (eav_formula (ecs_lift 2 c) (ecs_lift 2 w) (ecs_lift 2 n) (ecs_lift 2 B)
              (Var 0) (ecs_lift 2 value))))))).
Definition ecs_term_row_formula cap D slots stride values c w n B code assignment value :=
  And (Not (le D value))
    (Or (ecs_var_value_formula cap D slots code assignment value)
      (ecs_vh_value_formula cap D stride values c w n B code assignment value)).

(** Free slots: value, assignment, code, code bound, D, live slots,
    assignment-code bound, value table, tower code/width/height/value bound. *)
Definition ecs_term_row_template := ecs_term_row_formula
  (Var 3) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8) (Var 9) (Var 10) (Var 11)
  (Var 2) (Var 1) (Var 0).

Theorem ecs_truth_row_delta0 : delta0b TEA ecs_truth_row_template = true.
Proof. reflexivity. Qed.
Theorem ecs_truth_row_scoped : scoped 7 ecs_truth_row_template = true.
Proof. reflexivity. Qed.
Theorem ecs_term_row_delta0 : delta0b TEA ecs_term_row_template = true.
Proof. reflexivity. Qed.
Theorem ecs_term_row_scoped : scoped 12 ecs_term_row_template = true.
Proof. reflexivity. Qed.

Print Assumptions ecs_truth_row_delta0.
Print Assumptions ecs_truth_row_scoped.
Print Assumptions ecs_term_row_delta0.
Print Assumptions ecs_term_row_scoped.
