(** Closed numeral calculations compiled to actual EA deductions. Native
    numerical comparisons guide finite construction; they are not EA axioms. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticTreeCodes.
Module ArithmeticNumeralDeductions.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition order m : forall n,n<=m->forall G,derives G (Le (numeral n) (numeral m)).
Proof. induction m as [|m IH];intros [|n] H G;try apply zero;[exfalso;lia|].
  apply successor_monotone,IH;lia. Defined.
Definition add n m : forall G,derives G (Eq (Add (numeral n) (numeral m)) (numeral (n+m))).
Proof.
  induction m as [|m IH];intro G.
  - rewrite Nat.add_0_r;apply arithmetic,addition_zero.
  - rewrite Nat.add_succ_r;cbn [numeral].
    eapply transitivity;[apply arithmetic,addition_successor|apply successor,IH].
Defined.
Definition multiply n m : forall G,derives G (Eq (Mul (numeral n) (numeral m)) (numeral (n*m))).
Proof.
  induction m as [|m IH];intro G.
  - rewrite Nat.mul_0_r;apply arithmetic,multiplication_zero.
  - rewrite Nat.mul_succ_r;change (derives G (Eq (Mul (numeral n) (Succ (numeral m))) (numeral (n*m+n)))).
    eapply transitivity;[apply arithmetic,multiplication_successor|].
    eapply transitivity;[apply addition_left,IH|apply add].
Defined.
End ArithmeticNumeralDeductions.
Print Assumptions ArithmeticNumeralDeductions.order.
Print Assumptions ArithmeticNumeralDeductions.add.
Print Assumptions ArithmeticNumeralDeductions.multiply.
