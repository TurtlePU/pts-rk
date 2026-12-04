(** One elementary envelope for constructing Shift on a scoped original
    term. Its exponent depends on source context length and source code only. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticNumeralDeductions ArithmeticExponentLaws
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack ArithmeticNaturalTotality.
Module ArithmeticShiftEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition exponent n t:=Exp (ambient (Add n t)).
Definition limit B:=Exp (level 4 (exponent B B)).
Lemma exponent_rename n t f : rename_term f (exponent n t)=exponent (rename_term f n) (rename_term f t).
Proof. unfold exponent;cbn [rename_term];rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Lemma exponent_subst n t f : subst_term f (exponent n t)=exponent (subst_term f n) (subst_term f t).
Proof. unfold exponent;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition monotone G n t m s (HN:derives G (Le n m)) (HT:derives G (Le t s)) :
  derives G (Le (exponent n t) (exponent m s)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.monotone;assumption. Defined.
Definition small G n t : derives G (Le (numeral 5) (exponent n t)).
Proof. eapply transitive;[apply ambient_small|apply forget_successor,ArithmeticExponentLaws.lower]. Defined.
Definition input_envelope G n t v (HV:derives G (Le v (Add n t))) : derives G (envelope (exponent n t) v).
Proof.
  eapply enlarge;[apply forget_successor,ArithmeticExponentLaws.lower|].
  eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HV|apply value_envelope].
Defined.
Definition field_envelope G B v (HV:derives G (Le v B)) : derives G (envelope (exponent B B) v).
Proof. apply input_envelope;eapply transitive;[exact HV|apply extend_right]. Defined.
Definition call_bound G B k t u (HK:derives G (Le k B)) (HT:derives G (Le t B))
  (HU:derives G (envelope (exponent B B) u)) : derives G (Le (invoke Shift [k;t;u]) (limit B)).
Proof. apply ArithmeticCallEnvelope.call_bound;[apply small|].
  split;[apply field_envelope;exact HK|split;[apply field_envelope;exact HT|split;[exact HU|exact tt]]]. Defined.
Definition carrier_bound G B : derives G (Le B (limit B)).
Proof.
  eapply transitive;[exact (call_field G Shift [B;B;B] 0)|].
  apply call_bound;try apply reflexive;apply field_envelope,reflexive.
Defined.
Definition numeric_limit G B n (HN:derives G (Le n B)) :
  derives G (Le (ArithmeticNumericEnvelopes.head_limit n) (limit B)).
Proof.
  apply ArithmeticExponentLaws.monotone.
  eapply transitive;[apply level_monotone|apply level_increases with (k:=1)].
  eapply transitive;[apply ArithmeticNumericSlack.ambient_monotone;eapply transitive;[exact HN|apply extend_right]|].
  apply forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition positive_sum G n t (HT:derives G (Le (Succ Zero) t)) : derives G (Le (Succ n) (Add n t)).
Proof. eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone;exact HT]. Defined.
Definition leaf_envelope G n t i a (HI:derives G (Le (Succ i) n)) (HT:derives G (Le (Succ Zero) t))
  (HA:derives G (envelope (ambient (Succ i)) a)) : derives G (envelope (exponent n t) (unary TVar a)).
Proof.
  eapply enlarge.
  - eapply transitive;[apply ArithmeticExponentialSlack.next_numeric|].
    apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_strict.
    eapply transitive;[apply successor_monotone;exact HI|apply positive_sum;exact HT].
  - apply pair_envelope;[|exact HA].
    apply small_literal;[cbn [tag_number];lia|apply ambient_small].
Defined.
End ArithmeticShiftEnvelopes.
Print Assumptions ArithmeticShiftEnvelopes.call_bound.
Print Assumptions ArithmeticShiftEnvelopes.numeric_limit.
Print Assumptions ArithmeticShiftEnvelopes.leaf_envelope.
