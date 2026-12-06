(** Fixed-capacity de Bruijn prepend. The positive field count is recovered
    from the explicit power-of-two capacity and the recoder retains exactly
    that many low fields, even for a saturated assignment. *)
From Hw Require Import Syntax Theories ArithmeticGraphs EANativeRecodingSyntax.
Unset Implicit Arguments.

Definition ecs_raw_push_term assignment D value := add (mul (exp2 D) assignment) value.
Definition ecs_truncated_push_formula assignment D capacity value output :=
  bounded_exists capacity
    (And (Eq (ren_term S capacity) (exp2 (mul (ren_term S D) (succ (Var 0)))))
      (enc_recoded_formula
        (ecs_raw_push_term (ren_term S assignment) (ren_term S D) (ren_term S value))
        (ren_term S D) (ren_term S output) (ren_term S D) (Var 0))).
Definition ecs_truncated_push_template :=
  ecs_truncated_push_formula (Var 0) (Var 1) (Var 2) (Var 3) (Var 4).

Theorem ecs_truncated_push_delta0 : delta0b TEA ecs_truncated_push_template = true.
Proof. reflexivity. Qed.
Theorem ecs_truncated_push_scoped : scoped 5 ecs_truncated_push_template = true.
Proof. reflexivity. Qed.

Print Assumptions ecs_truncated_push_delta0.
Print Assumptions ecs_truncated_push_scoped.
