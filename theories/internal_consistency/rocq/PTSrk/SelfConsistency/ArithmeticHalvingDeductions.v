(** EA constructs the quotient by two, with an explicit even/odd remainder.
    This uses bounded induction and does not add a division function symbol. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions.
Module ArithmeticHalvingDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition half p h:=Or (Eq p (Add h h)) (Eq p (Succ (Add h h))).
Definition quotient p:=BEx p (half (shift_term p) (Var 0)).
Ltac conclusion A:=match goal with |-derives ?G _=>change (derives G A) end.
Definition total_all : derives [] (All (quotient (Var 0))).
Proof.
  apply induct;[unfold quotient,half;repeat constructor| |].
  - apply (ex_intro _ _ Zero).
    conclusion (And (Le Zero Zero) (half Zero Zero)).
    apply and_intro;[apply reflexive|apply or_left,symmetry;apply arithmetic,addition_zero].
  - apply all_intro,imp_intro.
    eapply ex_elim;[apply here|].
    match goal with |-derives ?G _=>assert (HL:derives G (Le (Var 0) (Var 1))) by
      (eapply and_left;apply here) end.
    eapply or_elim;[eapply and_right;apply here| |].
    + apply (ex_intro _ _ (Var 0)).
      conclusion (And (Le (Var 0) (Succ (Var 1))) (half (Succ (Var 1)) (Var 0))).
      apply and_intro;[apply successor_right,under;exact HL|apply or_right,successor;apply here].
    + apply (ex_intro _ _ (Succ (Var 0))).
      conclusion (And (Le (Succ (Var 0)) (Succ (Var 1)))
        (half (Succ (Var 1)) (Succ (Var 0)))).
      apply and_intro;[apply successor_monotone,under;exact HL|].
      apply or_left;eapply ArithmeticEquality.transitivity;[apply successor;apply here|].
      apply symmetry,double_successor.
Defined.
Definition total G i : derives G (quotient (Var i)).
Proof. exact (all_elim G _ (Var i) (closed G _ total_all)). Defined.
End ArithmeticHalvingDeductions.
Print Assumptions ArithmeticHalvingDeductions.total_all.
Print Assumptions ArithmeticHalvingDeductions.total.
