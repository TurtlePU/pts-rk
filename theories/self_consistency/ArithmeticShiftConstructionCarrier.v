(** All construction queries fit one carrier derived from the original
    Scope-fact carrier. Recursive calls never substitute an expanded bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticShiftEnvelopes.
Module ArithmeticShiftConstructionCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes.
Definition lift_fact G B S W T op xs (HC:derives G (Le (limit B) W))
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HF:derives G (fact S (Succ B) op xs)) : derives G (fact T (Succ W) op xs).
Proof.
  eapply ArithmeticModelCarrier.original_fact;[|exact MS|exact MT|exact HF].
  eapply transitive;[apply carrier_bound|exact HC].
Defined.
Definition head_bound G B S W n k t u (HC:derives G (Le (limit B) W))
  (HK:derives G (Le k n)) (HF:derives G (fact S (Succ B) Scope [n;t]))
  (HU:derives G (envelope (exponent n t) u)) : derives G (Le (invoke Shift [k;t;u]) W).
Proof.
  assert (HN:derives G (Le n B)) by (apply reflects;exact (field_bound G S (Succ B) Scope [n;t] 0 HF)).
  assert (HT:derives G (Le t B)) by (apply reflects;exact (field_bound G S (Succ B) Scope [n;t] 1 HF)).
  eapply transitive;[|exact HC].
  apply ArithmeticShiftEnvelopes.call_bound;[eapply transitive;[exact HK|exact HN]|exact HT|].
  eapply (enlarge _ (exponent n t));[apply ArithmeticShiftEnvelopes.monotone;[exact HN|exact HT]|exact HU].
Defined.
Definition numeric_capacity G B S W n t v (HC:derives G (Le (limit B) W))
  (HF:derives G (fact S (Succ B) Scope [n;t])) (HV:derives G (Le v n)) :
  derives G (Le (ArithmeticNumericEnvelopes.head_limit v) W).
Proof.
  eapply transitive;[apply numeric_limit|exact HC].
  eapply transitive;[exact HV|apply reflects;exact (field_bound G S (Succ B) Scope [n;t] 0 HF)].
Defined.
End ArithmeticShiftConstructionCarrier.
Print Assumptions ArithmeticShiftConstructionCarrier.head_bound.
Print Assumptions ArithmeticShiftConstructionCarrier.numeric_capacity.
