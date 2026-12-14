(** The one bounded induction predicate needed to recode fixed-width traces.
    In particular the old-code parameter is bounded before it is generalized. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EANativeCodingSyntax.
Unset Implicit Arguments.

Definition enc_fits_formula c w n v :=
  bounded_forall n
    (bounded_forall (ren_term S c)
      (Imp (field_formula (ren_term S (ren_term S c))
        (ren_term S (ren_term S w)) (Var 1) (Var 0))
        (Not (le (exp2 (ren_term S (ren_term S v))) (Var 0))))).

Definition enc_same_formula c w d v n :=
  bounded_forall n
    (bounded_forall (ren_term S c)
      (Imp (field_formula (ren_term S (ren_term S c))
        (ren_term S (ren_term S w)) (Var 1) (Var 0))
        (field_formula (ren_term S (ren_term S d))
          (ren_term S (ren_term S v)) (Var 1) (Var 0)))).

Definition enc_recoded_formula c w d v n :=
  And (sequence_bound_formula d v (succ n)) (enc_same_formula c w d v n).

Definition enc_recode_formula C w v n :=
  bounded_forall C
    (Imp (enc_fits_formula (Var 0) (ren_term S w) (ren_term S n) (ren_term S v))
      (bounded_exists (exp2 (mul (ren_term S v) (succ (ren_term S n))))
        (enc_recoded_formula (Var 1) (ren_term S (ren_term S w))
          (Var 0) (ren_term S (ren_term S v)) (ren_term S (ren_term S n))))).

Definition enc_recode_predicate :=
  enc_recode_formula (Var 1) (Var 2) (Var 3) (Var 0).

Lemma enc_recode_predicate_delta0 : delta0b TEA enc_recode_predicate = true.
Proof. reflexivity. Qed.

Print Assumptions enc_recode_predicate_delta0.
