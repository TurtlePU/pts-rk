(** Fixed Delta0 claim validity: a bounded typed formula is true at every
    bounded packed assignment whose live values belong to the model domain. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAProofSyntaxH
  EACodedSatisfactionAssignmentsSyntax EACodedSatisfactionRowsSyntax.
Unset Implicit Arguments.

Definition ecs_all_assignments_formula D slots stride truths code := bounded_forall stride
  (Imp (And (Not (le (ren_term S stride) (Var 0)))
    (ecs_assignment_formula (Var 0) (ren_term S D) (ren_term S slots)))
    (ecs_truth_formula (ren_term S truths) (ren_term S stride) (ren_term S code) (Var 0))).
Definition ecs_validity_formula cap D slots stride truths code :=
  And (le code cap) (And (eap_h_formula_graph code)
    (ecs_all_assignments_formula D slots stride truths code)).
Definition ecs_validity_template := ecs_validity_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 0).

Theorem ecs_validity_delta0 : delta0b TEA ecs_validity_template = true.
Proof. reflexivity. Qed.
Theorem ecs_validity_scoped : scoped 6 ecs_validity_template = true.
Proof. reflexivity. Qed.

Print Assumptions ecs_validity_delta0.
Print Assumptions ecs_validity_scoped.
