(** The literal Binary and Code heads fit one source-code envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope
  ArithmeticExponentLaws ArithmeticNumericEnvelopes ArithmeticSerializationBounds.
Module ArithmeticSerializationCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes
  ArithmeticSerializationBounds.ArithmeticSerializationBounds.
Definition binary_head G W t b d (HC:derives G (Le (limit t) W))
  (HD:derives G (Le d (ambient t))) (HB:derives G (Le (Succ b) (Exp (Succ d)))) :
  derives G (Le (invoke Binary [t;b;d]) W).
Proof.
  eapply transitive;[|exact HC].
  apply call_bound;[apply ambient_small|].
  split;[apply input_envelope|split;[eapply binary_envelope;[exact HD|exact HB]|split;[apply length_envelope;exact HD|exact tt]]].
Defined.
Definition code_head G W t (HC:derives G (Le (limit t) W)) : derives G (Le (invoke Code [t]) W).
Proof.
  eapply transitive;[|exact HC].
  eapply transitive;[apply call_bound;[apply ambient_small|split;[apply input_envelope|exact tt]]|].
  apply ArithmeticExponentLaws.monotone;apply (level_increases 2 _ (level 2 (exponent t))).
Defined.
Definition carrier_bound G t : derives G (Le t (limit t)).
Proof. eapply transitive;[exact (call_field G Code [t] 0)|apply code_head,reflexive]. Defined.
End ArithmeticSerializationCarrier.
Print Assumptions ArithmeticSerializationCarrier.binary_head.
Print Assumptions ArithmeticSerializationCarrier.code_head.
