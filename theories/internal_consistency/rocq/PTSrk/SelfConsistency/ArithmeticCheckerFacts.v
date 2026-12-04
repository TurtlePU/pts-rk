(** Guarded facts of the literal finite checker model. A table bit by itself is
    never used as a fact outside its carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence
  ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticHornOperatorActions
  ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticBoundedDigits.
Module ArithmeticCheckerFacts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticHornOperatorActions.ArithmeticHornOperatorActions ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticBoundedDigits.ArithmeticBoundedDigits.
Definition model V T n:=least (operator ArithmeticCheckerRules.program (shift_term V)) T n.
Definition fact T n op xs:=And (Le (Succ (invoke op xs)) n) (member T (invoke op xs)).
Lemma model_rename V T n f : rename_formula f (model V T n)=
  model (rename_term f V) (rename_term f T) (rename_term f n).
Proof. unfold model;rewrite least_rename,operator_rename;reflexivity. Qed.
Lemma fact_bounded T n op xs : bounded (fact T n op xs).
Proof. apply bounded_and;[constructor|apply digit_bounded]. Qed.
Lemma fact_rename T n op xs f : rename_formula f (fact T n op xs)=
  fact (rename_term f T) (rename_term f n) op (map (rename_term f) xs).
Proof. unfold fact;cbn [rename_formula rename_term];rewrite member_rename,invoke_rename;reflexivity. Qed.
Lemma fact_subst T n op xs s : subst_formula s (fact T n op xs)=
  fact (subst_term s T) (subst_term s n) op (map (subst_term s) xs).
Proof. unfold fact;cbn [subst_formula subst_term];rewrite member_subst,invoke_subst;reflexivity. Qed.
Definition field_bound G T n op xs i (H:derives G (fact T n op xs)) :
  derives G (Le (Succ (nth i xs Zero)) n).
Proof. eapply transitive;[apply successor_monotone,call_field|eapply and_left;exact H]. Defined.
Definition fact_equal G T n op xs ys (E:derives G (Eq (invoke op xs) (invoke op ys)))
  (H:derives G (fact T n op xs)) : derives G (fact T n op ys).
Proof. apply and_intro.
  - eapply left_equality;[apply successor;exact E|eapply and_left;exact H].
  - eapply member_equal;[exact E|eapply and_right;exact H].
Defined.
Definition two_equal G T n op x y u v (HX:derives G (Eq x u)) (HY:derives G (Eq y v))
  (H:derives G (fact T n op [x;y])) : derives G (fact T n op [u;v]).
Proof. exact (fact_equal G T n op [x;y] [u;v] (call_two_equal G op x y u v HX HY) H). Defined.
End ArithmeticCheckerFacts.
Print Assumptions ArithmeticCheckerFacts.field_bound.
