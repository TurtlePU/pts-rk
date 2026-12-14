(** The actual finite alphabet has positive six-bit encodings, compiled
    from numeral calculations to original Binary facts in EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticNumericEnvelopes ArithmeticSerializationBounds
  ArithmeticSerializationSyntax ArithmeticSerializationCarrier ArithmeticSerializationConstructors.
Module ArithmeticSerializationAtoms.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax
  ArithmeticSerializationCarrier.ArithmeticSerializationCarrier ArithmeticSerializationConstructors.ArithmeticSerializationConstructors.
Definition value_exact G tag : derives G (Eq (atom_value tag) (numeral (64+2*tag_number tag))).
Proof. eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticNumeralDeductions.multiply|apply ArithmeticNumeralDeductions.add]. Defined.
Definition value_positive G tag : derives G (Le (Succ Zero) (atom_value tag)).
Proof.
  eapply right_equality;[apply symmetry,value_exact|].
  exact (ArithmeticNumeralDeductions.order (64+2*tag_number tag) 1 ltac:(lia) G).
Defined.
Definition value_length G tag : derives G (Le (Succ (atom_value tag)) (Exp (Succ (numeral 6)))).
Proof.
  eapply left_equality;[apply symmetry,successor,value_exact|].
  eapply right_equality;[apply symmetry;exact (ArithmeticNumeralExponent.power 7 G)|].
  exact (ArithmeticNumeralDeductions.order 128 (S (64+2*tag_number tag)) ltac:(destruct tag;cbn [tag_number];lia) G).
Defined.
Definition length_bound G tag : derives G (Le (numeral 6) (ambient (atom tag))).
Proof.
  eapply transitive;[exact (ArithmeticNumeralDeductions.order 16 6 ltac:(lia) G)|].
  eapply transitive;[apply extend_left|apply ambient_lower].
Defined.
Definition atom_certificate G tag W T (HM:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit (atom tag)) W)) : derives G (certificate W T (atom tag)).
Proof.
  eapply introduce;apply and_intro;[apply value_positive|apply and_intro;[apply length_bound|apply and_intro;[apply value_length|]]].
  apply atom_binary;[exact HM|apply binary_head;[exact HC|apply length_bound|apply value_length]].
Defined.
End ArithmeticSerializationAtoms.
Print Assumptions ArithmeticSerializationAtoms.atom_certificate.
