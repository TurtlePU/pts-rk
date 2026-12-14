(** Uniform original-code bounds for binary serialization. Pair depth is
    charged to the input code, and serialization length remains linear in it. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws ArithmeticTreeCodes
  ArithmeticPairDeductions ArithmeticCallBounds ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack
  ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticNaturalTotality ArithmeticSerializationLaws.
Module ArithmeticSerializationBounds.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition exponent t:=ambient (Succ t).
Definition limit t:=Exp (level 4 (exponent t)).
Lemma exponent_rename t f : rename_term f (exponent t)=exponent (rename_term f t).
Proof. unfold exponent;rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Lemma exponent_subst t s : subst_term s (exponent t)=exponent (subst_term s t).
Proof. unfold exponent;rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma limit_rename t f : rename_term f (limit t)=limit (rename_term f t).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst t s : subst_term s (limit t)=limit (subst_term s t).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition exponent_monotone G t u (H:derives G (Le t u)) : derives G (Le (exponent t) (exponent u)).
Proof. apply ArithmeticNumericSlack.ambient_monotone,successor_monotone,H. Defined.
Definition limit_monotone G t u (H:derives G (Le t u)) : derives G (Le (limit t) (limit u)).
Proof. apply ArithmeticExponentLaws.monotone,level_monotone,exponent_monotone,H. Defined.
Definition pair_sum G a b : derives G (Le (Succ (Succ (Add a b))) (pair_term a b)).
Proof.
  unfold pair_term;eapply transitive;[|apply extend_right].
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor].
    eapply ArithmeticEquality.transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero].
  - apply ArithmeticAdditionOrder.monotone;[exact (ArithmeticNumeralDeductions.order 32 2 ltac:(lia) G)|apply ArithmeticPairDeductions.square_lower].
Defined.
Definition ambient_sum G a b : derives G (Eq (Add (ambient a) (ambient b)) (ambient (Succ (Add a b)))).
Proof.
  unfold ambient,ArithmeticNumericEnvelopes.exponent.
  eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
  apply multiplication_right.
  eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor,left_successor].
Defined.
Definition node_length G a b d e (HA:derives G (Le d (ambient a))) (HB:derives G (Le e (ambient b))) :
  derives G (Le (ArithmeticSerializationLaws.length d e) (ambient (pair_term a b))).
Proof.
  unfold ArithmeticSerializationLaws.length;eapply transitive;[apply successor_monotone,ArithmeticAdditionOrder.monotone;[exact HA|exact HB]|].
  eapply left_equality;[apply symmetry,successor,ambient_sum|].
  apply ArithmeticNumericSlack.ambient_strict,pair_sum.
Defined.
Definition length_padding G t d (HD:derives G (Le d (ambient t))) : derives G (Le (Add d (numeral 16)) (exponent t)).
Proof.
  eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
  apply ArithmeticAdditionOrder.left_monotone;exact HD.
Defined.
Definition length_envelope G t d (HD:derives G (Le d (ambient t))) : derives G (envelope (exponent t) d).
Proof. eapply transitive;[apply length_padding;exact HD|apply forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition input_envelope G t : derives G (envelope (exponent t) t).
Proof. eapply enlarge;[apply ArithmeticNumericSlack.ambient_monotone,successor_right,reflexive|apply value_envelope]. Defined.
Definition five_gap G t d (HD:derives G (Le d (ambient t))) :
  derives G (Le (Add (numeral 4) (Succ d)) (exponent t)).
Proof.
  eapply transitive;[|apply length_padding;exact HD].
  eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
  eapply left_equality;[apply symmetry,left_successor|].
  eapply left_equality;[apply arithmetic,addition_successor|].
  apply ArithmeticAdditionOrder.right_monotone;exact (ArithmeticNumeralDeductions.order 16 5 ltac:(lia) G).
Defined.
Definition binary_envelope G t d b (HD:derives G (Le d (ambient t)))
  (HB:derives G (Le (Succ b) (Exp (Succ d)))) : derives G (envelope (exponent t) b).
Proof.
  eapply transitive;[apply ambient_lower|].
  eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone;exact HB|].
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply ArithmeticExponentLaws.sum|].
    apply multiplication_left;exact (ArithmeticNumeralExponent.power 4 G).
  - apply ArithmeticExponentLaws.monotone,five_gap;exact HD.
Defined.
End ArithmeticSerializationBounds.
Print Assumptions ArithmeticSerializationBounds.node_length.
Print Assumptions ArithmeticSerializationBounds.binary_envelope.
