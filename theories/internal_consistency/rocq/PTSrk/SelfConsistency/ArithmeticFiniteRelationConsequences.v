(** Literal member elimination for bounded invariants and fixed-point inversion. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
  ArithmeticFiniteComprehension ArithmeticFiniteSetActions ArithmeticPrefixRules ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax ArithmeticFiniteFixedPoint ArithmeticFiniteRelationInduction.
Module ArithmeticFiniteRelationConsequences.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticPrefixRules.ArithmeticPrefixRules
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteFixedPoint.ArithmeticFiniteFixedPoint ArithmeticFiniteRelationInduction.ArithmeticFiniteRelationInduction.
Definition use_invariant G I L n x (H:derives G (invariant I L n))
  (HX:derives G (Le (Succ x) n)) (HM:derives G (member L x)) : derives G (inst x I).
Proof.
  pose proof (use_row G _ n x H HX) as D.
  cbn [inst subst_formula] in D;rewrite member_subst in D.
  cbn [subst_term replace_zero] in D;rewrite instantiate_shift_term in D.
  eapply imp_elim;[exact D|exact HM].
Defined.
Definition invert G p L n x (HP:bounded_expression p) (HL:derives G (least p L n))
  (HX:derives G (Le (Succ x) n)) (HM:derives G (member L x)) :
  derives G (formula_of (substitute (replace_zero x) p) L n).
Proof.
  pose proof (use_member G (image p L n) L n x (reverse G p L n HP HL) HX) as D.
  unfold image,inst in D;rewrite formula_subst,!instantiate_shift_term in D.
  eapply forward;[exact D|exact HM].
Defined.
End ArithmeticFiniteRelationConsequences.
Print Assumptions ArithmeticFiniteRelationConsequences.use_invariant.
Print Assumptions ArithmeticFiniteRelationConsequences.invert.
