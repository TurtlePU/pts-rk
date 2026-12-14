(** The same Shift envelope closes under all annotated binary constructors.
    Binder depth consumes part of the original parent-code gap. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticTreeCodes
  ArithmeticPairDeductions ArithmeticCallBounds ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticExponentLaws
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack ArithmeticShiftEnvelopes.
Module ArithmeticShiftNodeEnvelopes.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition middle n a b:=Add n (Succ (Add a b)).
Definition pair_sum G a b : derives G (Le (Succ (Add a b)) (pair_term a b)).
Proof.
  unfold pair_term;eapply transitive;[|apply extend_right].
  eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
  apply successor_monotone,ArithmeticPairDeductions.square_lower.
Defined.
Definition node_sum G tag a b : derives G (Le (Succ (Succ (Add a b))) (binary tag a b)).
Proof. eapply transitive;[apply successor_monotone,pair_sum|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition middle_first G n a b : derives G (Le (Add n a) (middle n a b)).
Proof. apply ArithmeticAdditionOrder.right_monotone,successor_right,extend_right. Defined.
Definition middle_second G q n a b : derives G (Le (Add (ArithmeticBinaryConstructors.next q n) b) (middle n a b)).
Proof.
  destruct q;cbn [ArithmeticBinaryConstructors.next].
  - eapply left_equality.
    + eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
    + apply ArithmeticAdditionOrder.right_monotone,successor_monotone,extend_left.
  - eapply left_equality.
    + eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
    + apply ArithmeticAdditionOrder.right_monotone,successor_monotone,extend_left.
  - apply ArithmeticAdditionOrder.right_monotone,successor_right,extend_left.
Defined.
Definition middle_parent G tag n a b : derives G (Le (Succ (middle n a b)) (Add n (binary tag a b))).
Proof.
  eapply left_equality;[apply arithmetic,addition_successor|].
  apply ArithmeticAdditionOrder.right_monotone,node_sum.
Defined.
Definition binary_envelope G q n a b x y
  (HA:derives G (envelope (ArithmeticShiftEnvelopes.exponent n a) x))
  (HB:derives G (envelope (ArithmeticShiftEnvelopes.exponent (ArithmeticBinaryConstructors.next q n) b) y)) :
  derives G (envelope (ArithmeticShiftEnvelopes.exponent n (binary (tag q) a b)) (binary (tag q) x y)).
Proof.
  eapply (enlarge _ (level 2 (Exp (ambient (middle n a b))))).
  - eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap,middle_parent.
  - apply pair_envelope.
    + apply small_literal;[destruct q;cbn [tag tag_number];lia|].
      eapply transitive;[|apply next_increases].
      eapply transitive;[apply ambient_small|apply forget_successor,ArithmeticExponentLaws.lower].
    + apply pair_envelope.
      * eapply enlarge;[|exact HA].
        apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,middle_first.
      * eapply enlarge;[|exact HB].
        apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,middle_second.
Defined.
End ArithmeticShiftNodeEnvelopes.
Print Assumptions ArithmeticShiftNodeEnvelopes.binary_envelope.
