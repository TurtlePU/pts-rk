(** Context insertion uses an envelope in the original context code and a
    fixed seed. Lifting never feeds an expanded context back into the envelope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticTreeCodes
  ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticExponentLaws
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack ArithmeticNaturalTotality
  ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNumeralDeductions ArithmeticNumeralExponent.
Module ArithmeticContextInsertionBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes.
Definition exponent seed D:=ArithmeticShiftEnvelopes.exponent (Succ seed) D.
Definition limit B:=Exp (level 5 (exponent B B)).
Definition query n D k E:=invoke Context [n;D;k;E].
Lemma exponent_rename seed D f : rename_term f (exponent seed D)=exponent (rename_term f seed) (rename_term f D).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst seed D f : subst_term f (exponent seed D)=exponent (subst_term f seed) (subst_term f D).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Lemma query_rename n D k E f : rename_term f (query n D k E)=query (rename_term f n) (rename_term f D) (rename_term f k) (rename_term f E).
Proof. unfold query;rewrite invoke_rename;reflexivity. Qed.
Lemma query_subst n D k E f : subst_term f (query n D k E)=query (subst_term f n) (subst_term f D) (subst_term f k) (subst_term f E).
Proof. unfold query;rewrite invoke_subst;reflexivity. Qed.
Definition raw_field G seed D x (HX:derives G (Le x (Add seed D))) :
  derives G (envelope (ambient (Add seed D)) x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|apply value_envelope]. Defined.
Definition context_tag G e (HE:derives G (Le (numeral 5) e)) :
  derives G (envelope (ArithmeticPairEnvelope.next e) (numeral (tag_number GExtend))).
Proof.
  eapply (enlarge _ (numeral 6)).
  - eapply transitive;[apply successor_monotone;exact HE|apply extend_right].
  - unfold envelope;eapply left_equality;[apply symmetry,ArithmeticNumeralDeductions.add|].
    eapply right_equality;[apply symmetry;exact (ArithmeticNumeralExponent.power 6 G)|].
    apply ArithmeticNumeralDeductions.order;change (27+16<=64);lia.
Defined.
Definition base G seed D A (HA:derives G (Le A seed)) :
  derives G (envelope (exponent seed D) (binary GExtend D A)).
Proof.
  eapply (enlarge _ (level 2 (ambient (Add seed D)))).
  - eapply transitive;[apply level_monotone,forget_successor,ArithmeticExponentLaws.lower|].
    eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
    eapply right_equality;[apply symmetry,left_successor|apply reflexive].
  - apply pair_envelope.
    + apply context_tag,ambient_small.
    + apply pair_envelope.
      * apply raw_field,extend_left.
      * apply raw_field;eapply transitive;[exact HA|apply extend_right].
Defined.
Definition lifted G seed n D A E B (HN:derives G (Le n seed))
  (HE:derives G (envelope (exponent seed D) E))
  (HB:derives G (envelope (ArithmeticShiftEnvelopes.exponent n A) B)) :
  derives G (envelope (exponent seed (binary GExtend D A)) (binary GExtend E B)).
Proof.
  eapply (enlarge _ (level 2 (Exp (ambient (middle (Succ seed) D A))))).
  - eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap,middle_parent.
  - apply pair_envelope.
    + apply context_tag.
      eapply transitive;[apply ambient_small|apply forget_successor,ArithmeticExponentLaws.lower].
    + apply pair_envelope.
      * eapply enlarge;[|exact HE].
        apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,middle_first.
      * eapply enlarge;[|exact HB].
        apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone.
        eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_right;exact HN|].
        exact (middle_second G AppNode (Succ seed) D A).
Defined.
Definition head_bound G B n D k E (HN:derives G (Le n B)) (HD:derives G (Le D B))
  (HK:derives G (Le k B)) (HE:derives G (envelope (exponent B D) E)) :
  derives G (Le (query n D k E) (limit B)).
Proof.
  apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
  split;[|split;[|split;[|split;[|exact tt]]]].
  - apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HN|eapply transitive;[apply successor_right,reflexive|apply extend_right]].
  - apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HD|apply extend_left].
  - apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact HK|eapply transitive;[apply successor_right,reflexive|apply extend_right]].
  - eapply enlarge;[apply ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact HD]|exact HE].
Defined.
End ArithmeticContextInsertionBounds.
Print Assumptions ArithmeticContextInsertionBounds.base.
Print Assumptions ArithmeticContextInsertionBounds.lifted.
Print Assumptions ArithmeticContextInsertionBounds.head_bound.
