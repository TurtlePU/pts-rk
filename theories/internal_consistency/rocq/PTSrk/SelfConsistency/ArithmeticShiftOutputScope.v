(** Scope and original Code guards for arbitrary supplied Shift outputs.
    The output envelope is derived by functionality, not an extra premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticCallBounds ArithmeticExponentLaws
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticShiftEnvelopes
  ArithmeticShiftConstructionCarrier ArithmeticShiftScope ArithmeticShiftEnvelopeAgreement ArithmeticSerializationBounds ArithmeticScopeSerialization.
Module ArithmeticShiftOutputScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
  ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes.
Definition successor_length G B R n t (HS:derives G (fact R (Succ B) Scope [n;t])) : derives G (Le (Succ n) B).
Proof.
  eapply transitive;[|apply reflects;eapply and_left;exact HS].
  eapply transitive;[apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition scope_head G B W n u (HC:derives G (Le (limit B) W))
  (HN:derives G (Le (Succ n) B)) (HU:derives G (envelope (exponent B B) u)) :
  derives G (Le (invoke Scope [Succ n;u]) W).
Proof.
  eapply transitive;[|exact HC].
  eapply transitive;[exact (ArithmeticCallEnvelope.call_bound G (exponent B B) Scope [Succ n;u]
    (small G B B) (field_envelope G B (Succ n) HN,(HU,tt)))|].
  apply ArithmeticExponentLaws.monotone;apply (level_increases 1 _ (level 3 (exponent B B))).
Defined.
Definition output_scope G B R W T n k t u (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
  (HF:derives G (fact T (Succ W) Shift [k;t;u])) : derives G (fact T (Succ W) Scope [Succ n;u]).
Proof.
  eapply ArithmeticShiftScope.scope_shift;[exact MT| |exact HF|].
  - exact (ArithmeticShiftConstructionCarrier.lift_fact G B R W T Scope [n;t] HC MS MT HS).
  - apply (scope_head G B W n u HC (successor_length G B R n t HS)).
    exact (ArithmeticShiftEnvelopeAgreement.common_bound G B R W T n k t u MS MT HC HK HS HF).
Defined.
Definition output_code G B R Z S W T n k t u (MS:derives G (model B R (Succ B)))
  (MZ:derives G (model Z S (Succ Z))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) Z)) (HD:derives G (Le (ArithmeticSerializationBounds.limit Z) W))
  (HK:derives G (Le k n)) (HS:derives G (fact R (Succ B) Scope [n;t]))
  (HF:derives G (fact S (Succ Z) Shift [k;t;u])) : derives G (fact T (Succ W) Code [u]).
Proof. eapply ArithmeticScopeSerialization.scope_code;[exact MZ|exact MT|exact HD|
  exact (output_scope G B R Z S n k t u MS MZ HC HK HS HF)]. Defined.
End ArithmeticShiftOutputScope.
Print Assumptions ArithmeticShiftOutputScope.output_scope.
Print Assumptions ArithmeticShiftOutputScope.output_code.
