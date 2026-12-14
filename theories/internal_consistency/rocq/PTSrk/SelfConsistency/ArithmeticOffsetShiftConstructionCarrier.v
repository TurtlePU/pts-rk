(** All construction queries fit one carrier derived from the original
    Scope-fact carrier. Recursive calls never substitute an expanded bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
  ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticOffsetShiftEnvelopes ArithmeticShiftEnvelopes ArithmeticAdditionOrder ArithmeticAdditionCancellation.
Module ArithmeticOffsetShiftConstructionCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticOffsetShiftEnvelopes.ArithmeticOffsetShiftEnvelopes.
Definition lift_fact G B S W T op xs (HC:derives G (Le (limit B) W))
  (MS:derives G (model B S (Succ B))) (MT:derives G (model W T (Succ W)))
  (HF:derives G (fact S (Succ B) op xs)) : derives G (fact T (Succ W) op xs).
Proof.
  eapply ArithmeticModelCarrier.original_fact;[|exact MS|exact MT|exact HF].
  eapply transitive;[apply carrier_bound|exact HC].
Defined.
Definition source_field G B S n t j (HF:derives G (fact S (Succ B) Scope [n;t])) : derives G (Le (nth j [n;t] Zero) B).
Proof. apply reflects;exact (field_bound G S (Succ B) Scope [n;t] j HF). Defined.
Definition head_bound G B S W d n k t u (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B))
 (HK:derives G (Le k n)) (HF:derives G (fact S (Succ B) Scope [n;t]))
 (HU:derives G (envelope (exponent d n t) u)) : derives G (Le (invoke Shift [k;d;t;u]) W).
Proof.
 pose proof (source_field G B S n t 0 HF) as HN;pose proof (source_field G B S n t 1 HF) as HT.
 eapply transitive;[|exact HC].
 apply ArithmeticOffsetShiftEnvelopes.call_bound;[eapply transitive;[exact HK|exact HN]|exact HD|exact HT|].
 eapply enlarge;[|exact HU].
 apply ArithmeticShiftEnvelopes.monotone;[apply ArithmeticAdditionOrder.monotone;[exact HN|exact HD]|
 eapply transitive;[exact HT|apply ArithmeticAdditionCancellation.extend_right]].
Defined.
Definition numeric_capacity G B S W d n t v (HC:derives G (Le (limit B) W)) (HD:derives G (Le d B))
 (HF:derives G (fact S (Succ B) Scope [n;t])) (HV:derives G (Le v (Add n d))) :
 derives G (Le (ArithmeticNumericEnvelopes.head_limit v) W).
Proof.
 eapply transitive;[apply numeric_limit|exact HC].
 eapply transitive;[exact HV|apply ArithmeticAdditionOrder.monotone;[exact (source_field G B S n t 0 HF)|exact HD]].
Defined.
End ArithmeticOffsetShiftConstructionCarrier.
Print Assumptions ArithmeticOffsetShiftConstructionCarrier.head_bound.
Print Assumptions ArithmeticOffsetShiftConstructionCarrier.numeric_capacity.
