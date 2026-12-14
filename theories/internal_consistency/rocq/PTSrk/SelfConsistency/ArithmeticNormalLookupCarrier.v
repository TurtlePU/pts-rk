(** One pair of larger carriers covers all normal lookup intermediates.
    The bound is a literal polynomial in the two source carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticNormalCallBounds ArithmeticRelativeModelCarrier ArithmeticNormalShift.
Module ArithmeticNormalLookupCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticScopeCarrier.ArithmeticScopeCarrier
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds.
Definition original_bound G V B W (HC:derives G (Le (scope_limit (Add V B)) W)) : derives G (Le B W).
Proof. eapply transitive;[apply extend_left|eapply carrier_bound;exact HC]. Defined.
Definition auxiliary_bound G V B Z (HC:derives G (Le (both_head (Add V B) (Add V B)) Z)) : derives G (Le V Z).
Proof.
  eapply transitive;[apply extend_right|].
  eapply transitive;[exact (call_field G (slot Normal) [Add V B;Add V B] 0)|].
  eapply transitive;[apply extend_right|exact HC].
Defined.
Definition both_fields G E Z n t (HC:derives G (Le (both_head E E) Z))
  (HN:derives G (Le n E)) (HT:derives G (Le t E)) : derives G (Le (both_head n t) Z).
Proof. eapply transitive;[|exact HC];apply ArithmeticAdditionOrder.monotone;
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]|
    apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]]. Defined.
Definition lift_aux G V B W Z R S T U op xs
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HT:derives G (model V R (Succ B) T (Succ V))) (HU:derives G (model Z S (Succ W) U (Succ Z)))
  (HF:derives G (fact T (Succ V) op xs)) : derives G (fact U (Succ Z) op xs).
Proof. eapply ArithmeticRelativeModelCarrier.two_model_fact;
  [eapply auxiliary_bound;exact HZ|eapply original_bound;exact HC|exact HR|exact HS|exact HT|exact HU|exact HF]. Defined.
Definition shift_normal G V B W Z R S U n k t u
  (HC:derives G (Le (scope_limit (Add V B)) W)) (HZ:derives G (Le (both_head (Add V B) (Add V B)) Z))
  (HR:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (HS:derives G (ArithmeticCheckerFacts.model W S (Succ W)))
  (HU:derives G (model Z S (Succ W) U (Succ Z))) (HN:derives G (Le (Succ n) (Add V B)))
  (HF:derives G (fact U (Succ Z) Normal [n;t]))
  (HK:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [k;t;u])) :
  derives G (fact U (Succ Z) Normal [Succ n;u]).
Proof.
  assert (HB:derives G (Le u (Add V B))) by
    (eapply transitive;[apply reflects;exact (field_bound G R (Succ B) Shift [k;t;u] 2 HK)|apply extend_left]).
  eapply (ArithmeticNormalShift.normal_shift _ true);[exact HS|exact HU|exact HF| | |].
  - eapply ArithmeticModelCarrier.original_fact;[eapply original_bound;exact HC|exact HR|exact HS|exact HK].
  - eapply head_bound;[exact HC|exact HN|exact HB].
  - exact (both_fields G (Add V B) Z (Succ n) u HZ HN HB).
Defined.
End ArithmeticNormalLookupCarrier.
Print Assumptions ArithmeticNormalLookupCarrier.lift_aux.
Print Assumptions ArithmeticNormalLookupCarrier.shift_normal.
