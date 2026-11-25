(** One fixed elementary envelope for direct offset renaming. Its height
    does not depend on the number of binders or on the offset. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
  ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticNumeralDeductions ArithmeticExponentLaws
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticBinaryConstructors ArithmeticShiftNodeEnvelopes ArithmeticDigitBounds.
Module ArithmeticOffsetShiftEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.
Definition seed B:=Add B B.
Definition exponent d n t:=ArithmeticShiftEnvelopes.exponent (Add n d) t.
Definition limit B:=Exp (level 5 (ArithmeticShiftEnvelopes.exponent (seed B) (seed B))).
Lemma exponent_rename d n t f : rename_term f (exponent d n t)=exponent (rename_term f d) (rename_term f n) (rename_term f t).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma exponent_subst d n t f : subst_term f (exponent d n t)=exponent (subst_term f d) (subst_term f n) (subst_term f t).
Proof. unfold exponent;rewrite ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Lemma limit_rename B f : rename_term f (limit B)=limit (rename_term f B).
Proof. unfold limit,seed;cbn [rename_term];rewrite level_rename,ArithmeticShiftEnvelopes.exponent_rename;reflexivity. Qed.
Lemma limit_subst B f : subst_term f (limit B)=limit (subst_term f B).
Proof. unfold limit,seed;cbn [subst_term];rewrite level_subst,ArithmeticShiftEnvelopes.exponent_subst;reflexivity. Qed.
Definition monotone G d n t e m s (HD:derives G (Le d e)) (HN:derives G (Le n m)) (HT:derives G (Le t s)) :
 derives G (Le (exponent d n t) (exponent e m s)).
Proof. apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.monotone;assumption|exact HT]. Defined.
Definition source_envelope G d n t : derives G (envelope (exponent d n t) t).
Proof. apply ArithmeticShiftEnvelopes.input_envelope,ArithmeticDigitBounds.extend_left. Defined.
Definition call_bound G B k d t u (HK:derives G (Le k B)) (HD:derives G (Le d B)) (HT:derives G (Le t B))
 (HU:derives G (envelope (ArithmeticShiftEnvelopes.exponent (seed B) (seed B)) u)) : derives G (Le (invoke Shift [k;d;t;u]) (limit B)).
Proof.
 apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticShiftEnvelopes.small|].
 split;[apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact HK|apply extend_right]|].
 split;[apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact HD|apply extend_right]|].
 split;[apply ArithmeticShiftEnvelopes.field_envelope;eapply transitive;[exact HT|apply extend_right]|split;[exact HU|exact tt]].
Defined.
Definition carrier_bound G B : derives G (Le B (limit B)).
Proof. eapply transitive;[exact (call_field G Shift [B;B;B;B] 0)|].
 apply call_bound;try apply reflexive;apply ArithmeticShiftEnvelopes.field_envelope,extend_right. Defined.
Definition shift_capacity G B : derives G (Le (ArithmeticShiftEnvelopes.limit (seed B)) (limit B)).
Proof. apply ArithmeticExponentLaws.monotone,next_increases. Defined.
Definition numeric_limit G B v (HV:derives G (Le v (seed B))) : derives G (Le (ArithmeticNumericEnvelopes.head_limit v) (limit B)).
Proof. eapply transitive;[apply ArithmeticShiftEnvelopes.numeric_limit;exact HV|apply shift_capacity]. Defined.
Definition leaf_envelope G d n t j a (HI:derives G (Le j (Add n d))) (HT:derives G (Le (Succ Zero) t))
 (HA:derives G (envelope (ambient j) a)) : derives G (envelope (exponent d n t) (unary TVar a)).
Proof.
 eapply enlarge.
 - eapply transitive;[apply ArithmeticExponentialSlack.next_numeric|].
   apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_strict.
   eapply transitive;[apply successor_monotone;exact HI|apply ArithmeticShiftEnvelopes.positive_sum;exact HT].
 - apply pair_envelope;[apply small_literal;[cbn [tag_number];lia|apply ambient_small]|exact HA].
Defined.
Definition depth_add G q n d : derives G (Eq (Add (ArithmeticBinaryConstructors.next q n) d) (ArithmeticBinaryConstructors.next q (Add n d))).
Proof. destruct q;cbn [ArithmeticBinaryConstructors.next];[apply left_successor|apply left_successor|apply eq_reflexivity]. Defined.
Definition binary_envelope G q d n a b x y
 (HA:derives G (envelope (exponent d n a) x))
 (HB:derives G (envelope (exponent d (ArithmeticBinaryConstructors.next q n) b) y)) :
 derives G (envelope (exponent d n (binary (ArithmeticBinaryConstructors.tag q) a b)) (binary (ArithmeticBinaryConstructors.tag q) x y)).
Proof.
 eapply ArithmeticShiftNodeEnvelopes.binary_envelope;[exact HA|].
 eapply enlarge;[|exact HB].
 apply ArithmeticShiftEnvelopes.monotone;[eapply right_equality;[apply depth_add|apply reflexive]|apply reflexive].
Defined.
End ArithmeticOffsetShiftEnvelopes.
Print Assumptions ArithmeticOffsetShiftEnvelopes.call_bound.
Print Assumptions ArithmeticOffsetShiftEnvelopes.leaf_envelope.
Print Assumptions ArithmeticOffsetShiftEnvelopes.binary_envelope.
