(** Existence of the literal auxiliary least model, with its bounded table
    code, as an EA deduction. No typing or normalization property is assumed. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticNormalizedProgram ArithmeticNormalizedFacts.
Module ArithmeticNormalizedModelExistence.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.
Definition exists_model G V R m n : derives G
  (BEx (capacity n) (model (shift_term V) (shift_term R) (shift_term m) (Var 0) (shift_term n))).
Proof.
  pose proof (construct_least G (operator program (shift_term V) (shift_term R) (shift_term m)) n
    (operator_bounded program (shift_term V) (shift_term R) (shift_term m))) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticNormalizedModelExistence.
Print Assumptions ArithmeticNormalizedModelExistence.exists_model.
