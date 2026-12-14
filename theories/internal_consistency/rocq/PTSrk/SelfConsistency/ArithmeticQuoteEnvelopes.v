(** Source-code envelopes for constructing identity readback certificates.
    The normal wrapper has one reserved pair layer over the atomic envelope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticTreeCodes
  ArithmeticCallSyntax ArithmeticCallBounds ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticCheckerProgram ArithmeticExponentLaws ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticQuoteSlack ArithmeticShiftNodeEnvelopes
  ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.
Module ArithmeticQuoteEnvelopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackFunctionSyntax.ArithmeticReadbackFunctionSyntax ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases.
Definition base t:=Exp (ambient t).
Definition exponent (normal:bool) t:=if normal then next (base t) else base t.
Definition limit V:=Exp (level 5 (exponent true V)).
Lemma base_rename t f : rename_term f (base t)=base (rename_term f t).
Proof. unfold base;cbn [rename_term];rewrite ArithmeticNaturalTotality.ambient_rename;reflexivity. Qed.
Lemma base_subst t f : subst_term f (base t)=base (subst_term f t).
Proof. unfold base;cbn [subst_term];rewrite ArithmeticNaturalTotality.ambient_subst;reflexivity. Qed.
Lemma exponent_rename normal t f : rename_term f (exponent normal t)=exponent normal (rename_term f t).
Proof. destruct normal;unfold exponent,next;cbn [rename_term];rewrite base_rename;reflexivity. Qed.
Lemma exponent_subst normal t f : subst_term f (exponent normal t)=exponent normal (subst_term f t).
Proof. destruct normal;unfold exponent,next;cbn [subst_term];rewrite base_subst;reflexivity. Qed.
Lemma limit_rename V f : rename_term f (limit V)=limit (rename_term f V).
Proof. unfold limit;cbn [rename_term];rewrite level_rename,exponent_rename;reflexivity. Qed.
Lemma limit_subst V f : subst_term f (limit V)=limit (subst_term f V).
Proof. unfold limit;cbn [subst_term];rewrite level_subst,exponent_subst;reflexivity. Qed.
Definition floor G normal t : derives G (Le (base t) (exponent normal t)).
Proof. destruct normal;[apply next_increases|apply reflexive]. Defined.
Definition ceiling G normal t : derives G (Le (exponent normal t) (exponent true t)).
Proof. destruct normal;[apply reflexive|apply next_increases]. Defined.
Definition monotone G normal t u (H:derives G (Le t u)) : derives G (Le (exponent normal t) (exponent normal u)).
Proof. destruct normal;try apply next_monotone;apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone;exact H. Defined.
Definition small G normal t : derives G (Le (numeral 6) (exponent normal t)).
Proof. eapply transitive;[apply ArithmeticQuoteSlack.base_small|apply floor]. Defined.
Definition input_envelope G V v (H:derives G (Le v V)) : derives G (envelope (exponent true V) v).
Proof.
  eapply (enlarge _ (ambient V)).
  - eapply transitive;[apply forget_successor,ArithmeticExponentLaws.lower|apply floor].
  - eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact H|apply value_envelope].
Defined.
Definition head_bound G normal V n t d (HN:derives G (Le n V)) (HT:derives G (Le t V))
  (HD:derives G (envelope (exponent normal t) d)) : derives G (Le (query (op normal) [n;t;d;t]) (limit V)).
Proof.
  apply call_bound.
  - eapply transitive;[|apply small]. exact (ArithmeticNumeralDeductions.order 6 5 ltac:(lia) _).
  - split;[apply input_envelope;exact HN|split;[apply input_envelope;exact HT|split;[|split;[apply input_envelope;exact HT|exact tt]]]].
    eapply (enlarge _ (exponent normal t));[eapply transitive;[apply monotone;exact HT|apply ceiling]|exact HD].
Defined.
Definition atomic_wrapper G t d (HD:derives G (envelope (exponent false t) d)) :
  derives G (envelope (exponent true t) (unary CVar d)).
Proof.
  apply pair_envelope;[|exact HD].
  apply ArithmeticQuoteSlack.literal;[cbn [tag_number];lia|apply ArithmeticQuoteSlack.base_small].
Defined.
Definition binary_envelope G q a b da db
  (HA:derives G (envelope (exponent (first_normal q) a) da))
  (HB:derives G (envelope (exponent true b) db)) :
  derives G (envelope (exponent (normal q) (binary (ArithmeticBinaryConstructors.tag q) a b))
    (binary (certificate_tag q) da db)).
Proof.
  eapply (enlarge _ (level 2 (next (base (Succ (Add a b)))))).
  - eapply transitive;[|apply floor].
    eapply transitive;[apply ArithmeticQuoteSlack.three_layers|].
    apply ArithmeticExponentLaws.monotone,ArithmeticQuoteSlack.ambient_six_gap,ArithmeticShiftNodeEnvelopes.node_sum.
  - apply pair_envelope.
    + apply ArithmeticQuoteSlack.literal;[destruct q;cbn [certificate_tag tag_number];lia|].
      eapply transitive;[apply ArithmeticQuoteSlack.base_small|].
      eapply transitive;apply next_increases.
    + apply pair_envelope.
      * eapply (enlarge _ (exponent (first_normal q) a));[|exact HA].
        eapply transitive;[apply ceiling|].
        apply (monotone _ true),successor_right,extend_right.
      * eapply (enlarge _ (exponent true b));[|exact HB].
        apply (monotone _ true),successor_right,ArithmeticDigitBounds.extend_left.
Defined.
End ArithmeticQuoteEnvelopes.
Print Assumptions ArithmeticQuoteEnvelopes.head_bound.
Print Assumptions ArithmeticQuoteEnvelopes.atomic_wrapper.
Print Assumptions ArithmeticQuoteEnvelopes.binary_envelope.
