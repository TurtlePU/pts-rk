(** Existence of the original least finite checker model inside EA.
    This is closure existence, not checker soundness or consistency. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation
  ArithmeticBoundedHornOperator ArithmeticHornOperatorActions ArithmeticCheckerRules ArithmeticCheckerFacts.
Module ArithmeticOriginalModelExistence.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticFiniteLeastRelation.ArithmeticFiniteLeastRelation
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticHornOperatorActions.ArithmeticHornOperatorActions
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition exists_model G V n : derives G (BEx (capacity n) (model (shift_term V) (Var 0) (shift_term n))).
Proof.
  pose proof (construct_least G (operator ArithmeticCheckerRules.program (shift_term V)) n
    (operator_bounded ArithmeticCheckerRules.program (shift_term V))) as H.
  unfold ArithmeticPositiveActions.insert in H;rewrite operator_rename in H;exact H.
Defined.
End ArithmeticOriginalModelExistence.
Print Assumptions ArithmeticOriginalModelExistence.exists_model.
