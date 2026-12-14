(** Finite exponent calculations as actual EA proof data, used only for small
    literal constants in the code-bound deductions. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticNumeralDeductions.
Module ArithmeticNumeralExponent.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition power n : forall G,derives G (Eq (Exp (numeral n)) (numeral (2^n))).
Proof.
  induction n as [|n IH];intro G;[apply arithmetic,exponent_zero|].
  replace (2^S n) with (2^n+2^n) by (rewrite Nat.pow_succ_r;lia).
  change (derives G (Eq (Exp (Succ (numeral n))) (numeral (2^n+2^n)))).
  eapply transitivity;[apply arithmetic,exponent_successor|].
  eapply transitivity;[apply addition;apply IH|apply ArithmeticNumeralDeductions.add].
Defined.
End ArithmeticNumeralExponent.
Print Assumptions ArithmeticNumeralExponent.power.
