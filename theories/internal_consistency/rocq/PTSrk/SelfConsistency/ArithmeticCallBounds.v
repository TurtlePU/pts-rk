(** Internal bounds for the actual tuple/call encoding and binary natural
    constructors used by the checker. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticProductComparison
  ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticCheckerProgram.
Module ArithmeticCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition forget_successor G s t (H:derives G (Le (Succ s) t)) : derives G (Le s t).
Proof. eapply transitive;[apply successor_right,reflexive|exact H]. Defined.
Definition field n xs : forall G,derives G (Le (nth n xs Zero) (tuple_term xs)).
Proof.
  revert n;induction xs as [|x xs IH];intros [|n] G;cbn [nth tuple_term].
  - apply zero.
  - apply zero.
  - apply forget_successor,ArithmeticPairDeductions.left_bound.
  - eapply transitive;[apply IH|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition call_field G op xs n : derives G (Le (nth n xs Zero) (invoke op xs)).
Proof. eapply transitive;[apply field|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition double_right G x y (H:derives G (Le one x)) :
  derives G (Le (Succ (Add y y)) (pair_term x y)).
Proof.
  assert (Hsum:derives G (Le (Succ y) (Add x y))).
  { eapply left_equality.
    - eapply ArithmeticEquality.transitivity;[apply left_successor|].
      apply successor,ArithmeticAdditionOrder.left_zero.
    - apply ArithmeticAdditionOrder.left_monotone;exact H. }
  pose proof (ArithmeticProductComparison.square_gap G y (Add x y) Hsum) as HS.
  eapply transitive.
  - eapply transitive;[|exact HS].
    apply successor_monotone,ArithmeticAdditionOrder.left_monotone,ArithmeticPairDeductions.square_lower.
  - unfold pair_term;eapply transitive;[apply extend_left|apply extend_right].
Defined.
Definition numeral_distinct n : forall m,n<>m->forall G,derives G (Not (Eq (numeral n) (numeral m))).
Proof.
  induction n;intros [|m] H G;cbn [numeral].
  - exfalso;apply H;reflexivity.
  - apply imp_intro;eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry,here].
  - apply arithmetic,successor_nonzero.
  - apply imp_intro;eapply imp_elim;[apply (IHn m);lia|].
    eapply imp_elim;[apply arithmetic,successor_injective|apply here].
Defined.
Definition different_calls G op oq xs ys (H:opcode_number op<>opcode_number oq)
  (E:derives G (Eq (invoke op xs) (invoke oq ys))) : derives G Bot.
Proof.
  eapply imp_elim;[apply numeral_distinct;exact H|].
  eapply ArithmeticPairDeductions.first;exact E.
Defined.
Definition first_argument G op x y u v (E:derives G (Eq (invoke op [x;y]) (invoke op [u;v]))) :
  derives G (Eq x u).
Proof. eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;exact E. Defined.
Definition second_argument G op x y u v (E:derives G (Eq (invoke op [x;y]) (invoke op [u;v]))) :
  derives G (Eq y v).
Proof. eapply ArithmeticPairDeductions.first;eapply ArithmeticPairDeductions.second;
  eapply ArithmeticPairDeductions.second;exact E. Defined.
End ArithmeticCallBounds.
Print Assumptions ArithmeticCallBounds.call_field.
Print Assumptions ArithmeticCallBounds.double_right.
Print Assumptions ArithmeticCallBounds.different_calls.
