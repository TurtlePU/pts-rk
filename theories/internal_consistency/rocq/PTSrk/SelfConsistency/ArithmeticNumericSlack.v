(** Gaps between numerical code envelopes, including the four exponent
    increments needed by two annotated constructor layers. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumericEnvelopes.
Module ArithmeticNumericSlack.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition four_plus G e : derives G (Eq (Add e (numeral 4)) (Succ (Succ (Succ (Succ e))))).
Proof.
  do 4 (eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor]).
  apply arithmetic,addition_zero.
Defined.
Definition ambient_monotone G n m (H:derives G (Le n m)) : derives G (Le (ambient n) (ambient m)).
Proof. apply scale_monotone,successor_monotone;exact H. Defined.
Definition ambient_four_gap G n m (H:derives G (Le (Succ n) m)) :
  derives G (Le (Succ (Succ (Succ (Succ (ambient n))))) (ambient m)).
Proof.
  eapply transitive;[|apply ambient_monotone;exact H].
  eapply left_equality;[apply four_plus|].
  eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
  apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition ambient_strict G n m (H:derives G (Le (Succ n) m)) : derives G (Le (Succ (ambient n)) (ambient m)).
Proof. apply forget_successor,forget_successor,forget_successor,ambient_four_gap;exact H. Defined.
End ArithmeticNumericSlack.
Print Assumptions ArithmeticNumericSlack.ambient_four_gap.
