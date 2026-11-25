(** Assemble literal relative-Horn clause proofs into an actual finite
    closure deduction. The new query and every recursive premise retain their
    own carrier bounds. No least-model assumption is made about the candidate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticInductionSyntax ArithmeticFiniteComprehension ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases
  ArithmeticRelativeInstanceSyntax.
Module ArithmeticRelativeHornClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeInstanceSyntax.ArithmeticRelativeInstanceSyntax.
Definition query_context G n:=Le (Succ (Var 0)) (shift_term n)::Le (Var 0) (shift_term n)::map shift_formula G.
Definition close G P V R m T n
  (HP:branches P (query_context G n) (shift_term V) (shift_term R) (shift_term m)
    (shift_term T) (shift_term n) (Var 0) (member (shift_term T) (Var 0))) :
  derives G (closed (operator P (shift_term V) (shift_term R) (shift_term m)) T n).
Proof.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply run.
  - eapply branches_weaken;[|exact HP]. intros A HA;right;exact HA.
  - rewrite program_self;apply here.
Defined.
End ArithmeticRelativeHornClosure.
Print Assumptions ArithmeticRelativeHornClosure.close.
