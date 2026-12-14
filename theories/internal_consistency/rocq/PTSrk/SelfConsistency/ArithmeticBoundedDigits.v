(** The existing quotient/remainder digit certificate with bounded witnesses.
    All three witnesses are at most the encoded table itself. This module
    supplies literal bounded syntax and its native coding agreement, not an
    EA theorem inferred from standard-model truth. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax
  ArithmeticTableDigits ArithmeticTraceSyntax.
Module ArithmeticBoundedDigits.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax.

Definition body T b i x:=And
  (Eq (up3 T) (Add (Mul (Exp (Mul (up3 b) (up3 i))) (Var 2)) (Var 1)))
  (And (Le (Succ (Var 1)) (Exp (Mul (up3 b) (up3 i))))
    (And (Eq (Var 2) (Add (Mul (Exp (up3 b)) (Var 0)) (up3 x)))
      (Le (Succ (up3 x)) (Exp (up3 b))))).
Definition digitF T b i x:=BEx T (BEx (shift_term T)
  (BEx (shift_term (shift_term T)) (body T b i x))).
Theorem digit_bounded T b i x : bounded (digitF T b i x).
Proof. unfold digitF,body;repeat constructor. Qed.
Theorem digit_exact T b i x v : holds v (digitF T b i x)<->
  digit_relation (term_value v T) (term_value v b) (term_value v i) (term_value v x).
Proof.
  unfold digitF,BEx,body;cbn [holds term_value extend].
  unfold digit_relation;split.
  - intros [q [HQ [r [HR [k [HK H]]]]]];rewrite !up3_value in H;exists q,r,k;exact H.
  - intros [q [r [k [HT [HR [HQ HX]]]]]].
    pose proof (power_positive (term_value v b*term_value v i)) as HP.
    pose proof (power_positive (term_value v b)) as HB.
    exists q;split;[rewrite shift_term_value;nia|].
    exists r;split;[rewrite !shift_term_value;nia|].
    exists k;split;[rewrite !shift_term_value;nia|].
    rewrite !up3_value;tauto.
Qed.
Corollary digit_value T b i x v : holds v (digitF T b i x)<->
  digit (term_value v T) (term_value v b) (term_value v i)=term_value v x.
Proof. rewrite digit_exact;apply digit_relation_exact. Qed.
End ArithmeticBoundedDigits.
Print Assumptions ArithmeticBoundedDigits.digit_bounded.
Print Assumptions ArithmeticBoundedDigits.digit_exact.
