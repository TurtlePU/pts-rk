(** Recover the shifted binder replacement link from a shift of its ORIGINAL
    replacement code. All output and head bounds use one fixed shift carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticFactTransport
  ArithmeticShiftEnvelopes ArithmeticShiftEnvelopeAgreement ArithmeticShiftReverseCompletion ArithmeticShiftFunctionality ArithmeticScopeCarrier
  ArithmeticSubstitutionScopeNodes ArithmeticSubstitutionTransportCarrier.
Module ArithmeticSubstitutionTransportLinks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope
  ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport.
Definition link_head G V Z v vb (HC:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (HV:derives G (envelope (ArithmeticShiftEnvelopes.exponent V V) v))
  (HB:derives G (envelope (ArithmeticShiftEnvelopes.exponent V V) vb)) :
  derives G (Le (invoke Shift [Zero;v;vb]) Z).
Proof.
  eapply transitive;[|exact HC].
  apply call_bound;[apply ArithmeticShiftEnvelopes.small|].
  split;[apply ArithmeticShiftEnvelopes.field_envelope,zero|split;[exact HV|split;[exact HB|exact tt]]].
Defined.
Definition replacement_scope G q B R V U n u ub (MR:derives G (model B R (Succ B))) (MU:derives G (model V U (Succ V)))
  (HC:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) (HN:derives G (Le (Succ n) B))
  (HS:derives G (fact U (Succ V) Scope [n;u])) (HL:derives G (link q R (Succ B) u ub)) :
  derives G (fact U (Succ V) Scope [next q n;ub]).
Proof. exact (ArithmeticSubstitutionScopeNodes.replacement_scope G q B V R U n u ub HC MR MU HN HS HL). Defined.
Definition complete_link G q B R V U Z S n k u ub v vb
  (MR:derives G (model B R (Succ B))) (MU:derives G (model V U (Succ V))) (MS:derives G (model Z S (Succ Z)))
  (HC:derives G (Le (ArithmeticScopeCarrier.scope_limit B) V)) (HD:derives G (Le (ArithmeticShiftEnvelopes.limit V) Z))
  (HN:derives G (Le (Succ n) B)) (HK:derives G (Le k n))
  (HS:derives G (fact U (Succ V) Scope [n;u])) (HL:derives G (link q R (Succ B) u ub))
  (HF:derives G (fact S (Succ Z) Shift [k;u;v])) (HB:derives G (fact S (Succ Z) Shift [next q k;ub;vb])) :
  derives G (link q S (Succ Z) v vb).
Proof.
  pose proof (replacement_scope G q B R V U n u ub MR MU HC HN HS HL) as Hscope.
  pose proof (ArithmeticShiftEnvelopeAgreement.common_bound G V U Z S n k u v MU MS HD HK HS HF) as Henv.
  assert (Hnext:derives G (Le (next q k) (next q n))) by (destruct q;cbn [next];try apply successor_monotone;exact HK).
  pose proof (ArithmeticShiftEnvelopeAgreement.common_bound G V U Z S (next q n) (next q k) ub vb MU MS HD Hnext Hscope HB) as Henvb.
  destruct q;cbn [link next] in HL,HB |- *.
  - eapply ArithmeticShiftReverseCompletion.shift_complete;[exact MS|apply zero|exact HF|exact HB| |].
    + exact (ArithmeticSubstitutionTransportCarrier.source_fact G B R V Z S Shift [Zero;u;ub] MR MS HC HD HL).
    + exact (link_head G V Z v vb HD Henv Henvb).
  - eapply ArithmeticShiftReverseCompletion.shift_complete;[exact MS|apply zero|exact HF|exact HB| |].
    + exact (ArithmeticSubstitutionTransportCarrier.source_fact G B R V Z S Shift [Zero;u;ub] MR MS HC HD HL).
    + exact (link_head G V Z v vb HD Henv Henvb).
  - eapply ArithmeticShiftFunctionality.shift_unique;[exact MS|exact HF|].
    eapply transport;[|exact HB].
    split;[apply eq_reflexivity|split;[apply symmetry;exact HL|split;[apply eq_reflexivity|exact tt]]].
Defined.
End ArithmeticSubstitutionTransportLinks.
Print Assumptions ArithmeticSubstitutionTransportLinks.replacement_scope.
Print Assumptions ArithmeticSubstitutionTransportLinks.complete_link.
