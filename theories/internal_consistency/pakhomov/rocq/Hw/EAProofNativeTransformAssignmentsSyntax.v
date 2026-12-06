(** A literal Delta0 comparison of packed assignments for cutoff renaming.
    Template slots are right, left, depth, code cap, and value bound. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAProofSyntaxTransformTerm.
Unset Implicit Arguments.

Definition eant_rename_low_formula cap D depth left right := bounded_forall cap
  (bounded_forall (ren_term S D)
    (Imp (Not (le (eapt_lift 2 depth) (Var 1)))
      (Iff (field_formula (eapt_lift 2 left) (eapt_lift 2 D) (Var 1) (Var 0))
        (field_formula (eapt_lift 2 right) (eapt_lift 2 D) (Var 1) (Var 0))))).
Definition eant_rename_high_formula cap D depth left right := bounded_forall cap
  (bounded_forall (ren_term S cap) (bounded_forall (eapt_lift 2 D)
    (Imp (And (le (eapt_lift 3 depth) (Var 2)) (Eq (succ (Var 2)) (Var 1)))
      (Iff (field_formula (eapt_lift 3 left) (eapt_lift 3 D) (Var 2) (Var 0))
        (field_formula (eapt_lift 3 right) (eapt_lift 3 D) (Var 1) (Var 0)))))).
Definition eant_rename_assignments_formula cap D depth left right :=
  And (eant_rename_low_formula cap D depth left right)
    (eant_rename_high_formula cap D depth left right).
Definition eant_rename_assignments_template :=
  eant_rename_assignments_formula (Var 3) (Var 4) (Var 2) (Var 1) (Var 0).

Theorem eant_rename_assignments_delta0 : delta0b TEA eant_rename_assignments_template = true.
Proof. reflexivity. Qed.
Theorem eant_rename_assignments_scoped : scoped 5 eant_rename_assignments_template = true.
Proof. reflexivity. Qed.
Print Assumptions eant_rename_assignments_delta0.
Print Assumptions eant_rename_assignments_scoped.
