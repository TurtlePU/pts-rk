(** Uniform ordinal recursion is represented by an ordinary bounded trace.
    Field zero is the result; field k is empty.  Every edge is exact set
    successor.  The induction predicate retains a spare source tower step. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAAckermannSyntax.
Unset Implicit Arguments.

Definition eao_successor_formula a b :=
  And (le a b)
    (bounded_forall b
      (Iff (eaa_member_formula (Var 0) (ren_term S b))
        (Or (Eq (Var 0) (ren_term S a))
          (eaa_member_formula (Var 0) (ren_term S a))))).

Definition eao_relation_formula := eao_successor_formula (Var 1) (Var 0).
Definition eao_trace_formula c w n B := trace_formula c w n zero B eao_relation_formula.

(** Under d,t,i,k,c,w,n,B, the extra result witness is bounded by B. *)
Definition eao_stage_result :=
  And (eao_trace_formula (Var 0) (Var 7) (Var 3) (Var 7))
    (bounded_exists (Var 7)
      (And (field_formula (Var 1) (Var 8) zero (Var 0))
        (Not (le (Var 2) (Var 0))))).

(** Under t,i,k,c,w,n,B.  The explicit capacity is 2^(B*(k+1)). *)
Definition eao_stage_body :=
  Imp (Not (le (Var 5) (add (Var 1) (Var 2))))
    (Imp (field_formula (Var 3) (Var 4) (Var 1) (Var 0))
      (bounded_exists (exp2 (mul (Var 6) (succ (Var 2)))) eao_stage_result)).

(** Slot zero is the induction index k; parameters are c,w,n,B. *)
Definition eao_stage_predicate :=
  bounded_forall (Var 3) (bounded_forall (Var 5) eao_stage_body).

Theorem eao_relation_delta0 : delta0b TEA eao_relation_formula = true.
Proof. reflexivity. Qed.
Theorem eao_relation_scoped : scoped 2 eao_relation_formula = true.
Proof. reflexivity. Qed.
Theorem eao_relation_lift :
  ren (up_ren (up_ren S)) eao_relation_formula = eao_relation_formula.
Proof. reflexivity. Qed.

Theorem eao_trace_delta0 c w n B : term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA B = true ->
  delta0b TEA (eao_trace_formula c w n B) = true.
Proof. intros. apply trace_formula_delta0; assumption || reflexivity. Qed.

Theorem eao_stage_delta0 : delta0b TEA eao_stage_predicate = true.
Proof. reflexivity. Qed.
Theorem eao_stage_scoped : scoped 5 eao_stage_predicate = true.
Proof. reflexivity. Qed.

Print Assumptions eao_relation_delta0.
Print Assumptions eao_stage_delta0.
Print Assumptions eao_stage_scoped.
