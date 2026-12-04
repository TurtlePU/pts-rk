(** Fixed elementary bounds for all identity-replacement queries. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws
  ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticVariableListBounds ArithmeticHereditaryProgram
  ArithmeticEnvironmentLookupShiftConstruction.
Module ArithmeticIdentityWorkerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticVariableListBounds.ArithmeticVariableListBounds.
Definition carrier G B : derives G (Le B (limit B)).
Proof. eapply code_bound;[apply reflexive|apply field_envelope,reflexive]. Defined.
Definition five G B op a b c d e
  (HA:derives G (Le a B)) (HB:derives G (Le b B)) (HC:derives G (Le c B))
  (HD:derives G (Le d B)) (HE:derives G (Le e B)) :
  derives G (Le (invoke op [a;b;c;d;e]) (limit B)).
Proof.
  apply (call_bound G (exponent B B));[apply small|].
  split;[apply field_envelope;exact HA|split;[apply field_envelope;exact HB|]].
  split;[apply field_envelope;exact HC|split;[apply field_envelope;exact HD|]].
  split;[apply field_envelope;exact HE|exact tt].
Defined.
Definition lookup_capacity G B : derives G (Le (ArithmeticEnvironmentLookupShiftConstruction.limit B) (limit B)).
Proof.
  eapply transitive;[apply (call_bound G (exponent B B));[apply small|]|].
  - split;[apply field_envelope,reflexive|split;[apply field_envelope,reflexive|split;[apply field_envelope,reflexive|exact tt]]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 2 G (level 4 (exponent B B))).
Defined.
Definition zero_capacity G B : derives G (Le (invoke Natural [Zero;Zero]) (limit B)).
Proof.
  eapply transitive;[apply (call_bound G (exponent B B));[apply small|]|].
  - split;[apply field_envelope,zero|split;[apply field_envelope,zero|exact tt]].
  - apply ArithmeticExponentLaws.monotone;exact (level_increases 3 G (level 3 (exponent B B))).
Defined.
End ArithmeticIdentityWorkerBounds.
Print Assumptions ArithmeticIdentityWorkerBounds.five.
Print Assumptions ArithmeticIdentityWorkerBounds.lookup_capacity.
