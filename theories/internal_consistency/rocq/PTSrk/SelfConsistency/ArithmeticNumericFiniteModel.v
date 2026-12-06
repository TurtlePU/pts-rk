(** A concrete invariant of the ORIGINAL finite checker model: decoded natural
    values are bounded by their literal auxiliary codes. Carrier guards are
    retained; arbitrary bits outside the model are never treated as members. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticNumericInvariant ArithmeticNumericPreservation
  ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticHornPredicateSoundness
  ArithmeticFiniteRelationInduction ArithmeticFiniteRelationConsequences ArithmeticFiniteComprehension.
Module ArithmeticNumericFiniteModel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticHornPredicateSoundness.ArithmeticHornPredicateSoundness
  ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction
  ArithmeticFiniteRelationConsequences.ArithmeticFiniteRelationConsequences
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Definition numeric_invariant G L W
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term W)) L (Succ W))) :
  derives G (invariant ArithmeticNumericInvariant.invariant L (Succ W)).
Proof.
  eapply ArithmeticFiniteRelationInduction.induction.
  - exact ArithmeticNumericInvariant.invariant_bounded.
  - exact HL.
  - apply preserve,ArithmeticOrderDeductions.closed;exact ArithmeticNumericPreservation.program_preserves.
Defined.
Definition natural_value_bound G L W x y
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term W)) L (Succ W)))
  (HX:derives G (Le (Succ (invoke Natural [x;y])) (Succ W)))
  (HM:derives G (member L (invoke Natural [x;y]))) : derives G (Le y x).
Proof. apply ArithmeticNumericInvariant.natural_bound;eapply use_invariant;
  [apply numeric_invariant;exact HL|exact HX|exact HM]. Defined.
Definition positive_value_bound G L W x y
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term W)) L (Succ W)))
  (HX:derives G (Le (Succ (invoke Positive [x;y])) (Succ W)))
  (HM:derives G (member L (invoke Positive [x;y]))) : derives G (Le y x).
Proof. apply ArithmeticNumericInvariant.positive_bound;eapply use_invariant;
  [apply numeric_invariant;exact HL|exact HX|exact HM]. Defined.
End ArithmeticNumericFiniteModel.
Print Assumptions ArithmeticNumericFiniteModel.numeric_invariant.
Print Assumptions ArithmeticNumericFiniteModel.natural_value_bound.
Print Assumptions ArithmeticNumericFiniteModel.positive_value_bound.
