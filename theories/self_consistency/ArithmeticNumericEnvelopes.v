(** Actual EA bounds used to construct original numeric facts. Positive code
    plus 16 is bounded by 2^(16*n); the enclosing call has three pair levels. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticProductComparison ArithmeticMultiplicationOrder
  ArithmeticMultiplicationLaws ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticPositiveCases ArithmeticNumeralDeductions ArithmeticPaddedPairBounds
  ArithmeticPairEnvelope ArithmeticCallEnvelope.
Module ArithmeticNumericEnvelopes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPositiveCases.ArithmeticPositiveCases
  ArithmeticPaddedPairBounds.ArithmeticPaddedPairBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition exponent n:=Mul (numeral 16) n.
Definition ambient n:=exponent (Succ n).
Definition head_limit n:=Exp (level 3 (ambient n)).
Definition code_bound n a:=envelope (exponent n) a.
Lemma exponent_rename n f : rename_term f (exponent n)=exponent (rename_term f n).
Proof. unfold exponent;cbn [rename_term];rewrite ?numeral_rename;reflexivity. Qed.
Lemma exponent_subst n s : subst_term s (exponent n)=exponent (subst_term s n).
Proof. unfold exponent;cbn [subst_term];rewrite ?numeral_subst;reflexivity. Qed.
Lemma head_limit_rename n f : rename_term f (head_limit n)=head_limit (rename_term f n).
Proof. unfold head_limit,ambient;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma head_limit_subst n s : subst_term s (head_limit n)=head_limit (subst_term s n).
Proof. unfold head_limit,ambient;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Lemma code_bound_rename n a f : rename_formula f (code_bound n a)=code_bound (rename_term f n) (rename_term f a).
Proof. unfold code_bound;rewrite envelope_rename,exponent_rename;reflexivity. Qed.
Definition scale_monotone G n m (H:derives G (Le n m)) : derives G (Le (exponent n) (exponent m)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,H. Defined.
Definition scale_lower G n : derives G (Le n (exponent n)).
Proof.
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right].
  - apply ArithmeticProductComparison.left_monotone.
    change (derives G (Le (numeral 1) (numeral 16)));apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition ambient_lower G n : derives G (Le (Add n (numeral 16)) (ambient n)).
Proof.
  eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
  apply ArithmeticAdditionOrder.monotone;[apply scale_lower|apply reflexive].
Defined.
Definition ambient_small G n : derives G (Le (numeral 5) (ambient n)).
Proof. eapply transitive;[|apply ambient_lower].
  eapply transitive;[|apply extend_left];apply ArithmeticNumeralDeductions.order;lia. Defined.
Definition value_envelope G n : derives G (envelope (ambient n) n).
Proof. eapply transitive;[apply ambient_lower|apply forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition code_enlarge G n a (H:derives G (code_bound n a)) : derives G (envelope (ambient n) a).
Proof. eapply enlarge;[apply scale_monotone,successor_right,reflexive|exact H]. Defined.
Definition head_bound G op n a (H:derives G (envelope (ambient n) a)) :
  derives G (Le (invoke op [a;n]) (head_limit n)).
Proof. apply call_bound;[apply ambient_small|split;[exact H|split;[apply value_envelope|exact tt]]]. Defined.
Definition positive_head_bound G n a (H:derives G (code_bound n a)) :
  derives G (Le (invoke Positive [a;n]) (head_limit n)).
Proof. apply head_bound,code_enlarge,H. Defined.
Definition head_monotone G n m (H:derives G (Le n m)) : derives G (Le (head_limit n) (head_limit m)).
Proof. apply ArithmeticExponentLaws.monotone,level_monotone,scale_monotone,successor_monotone,H. Defined.
Definition code_mono G n m a (H:derives G (Le n m)) (HC:derives G (code_bound n a)) : derives G (code_bound m a).
Proof. eapply enlarge;[apply scale_monotone;exact H|exact HC]. Defined.
Definition digit_double_bound G odd n a (H:derives G (code_bound n a)) :
  derives G (code_bound (Add n n) (constructor odd a)).
Proof.
  eapply transitive;[apply digit_padding|].
  eapply right_equality.
  - eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
    apply exponential,symmetry,ArithmeticMultiplicationLaws.distribute_right.
  - apply ArithmeticProductComparison.monotone;exact H.
Defined.
Definition digit_bound G odd n a (H:derives G (code_bound n a)) :
  derives G (code_bound (value odd n) (constructor odd a)).
Proof. destruct odd.
  - eapply code_mono;[apply successor_right,reflexive|apply digit_double_bound;exact H].
  - apply digit_double_bound;exact H.
Defined.
Definition one_bound G : derives G (code_bound (Succ Zero) (Succ Zero)).
Proof.
  unfold code_bound,envelope,exponent.
  eapply left_equality;[apply symmetry;exact (ArithmeticNumeralDeductions.add 1 16 G)|].
  eapply right_equality;[apply symmetry,exponential,ArithmeticMultiplicationLaws.one_right|].
  exact (ArithmeticExponentLaws.lower G (numeral 16)).
Defined.
End ArithmeticNumericEnvelopes.
Print Assumptions ArithmeticNumericEnvelopes.positive_head_bound.
Print Assumptions ArithmeticNumericEnvelopes.digit_bound.
Print Assumptions ArithmeticNumericEnvelopes.one_bound.
