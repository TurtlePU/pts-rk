(** ORIGINAL checker traces belong to every bounded closed model of the
    ORIGINAL finite program. This is actual EA deduction data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticTraceSyntax ArithmeticProgramTrace ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator ArithmeticHornInstanceSyntax
  ArithmeticHornClosureLaws ArithmeticBoundedTraceInvariant ArithmeticFiniteComprehension ArithmeticBoundedDigits
  ArithmeticCheckerArithmetization ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCallSyntax.
Module ArithmeticTraceFiniteModel.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticProgramTrace.ArithmeticProgramTrace ArithmeticPositiveSyntax.ArithmeticPositiveSyntax
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator
  ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticHornClosureLaws.ArithmeticHornClosureLaws
  ArithmeticBoundedTraceInvariant.ArithmeticBoundedTraceInvariant
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax.
Lemma predicate_bounded T n : bounded (predicate T n).
Proof. apply bounded_and;[constructor|apply digit_bounded]. Qed.
Definition trace_member G P x T
  (HC:derives G (closed (operator P (shift_term (Var 0))) T (Succ (Var 0))))
  (HT:derives G (embed (predicate_trace P x))) : derives G (member T (shift_term x)).
Proof.
  pose proof (predicate_trace_eliminate G (predicate T (Succ (Var 0))) P x
    (predicate_bounded T (Succ (Var 0))) (program_laws G P (Var 0) T HC) HT) as D.
  rewrite predicate_inst in D;eapply and_right;exact D.
Defined.
Definition checker_member G T
  (HC:derives G (closed (operator ArithmeticCheckerRules.program (Var 1)) T (Succ (Var 0))))
  (HA:derives G (embed ArithmeticCheckerArithmetization.A)) :
  derives G (member T (invoke BottomQuery [Var 1])).
Proof.
  pose proof (trace_member G ArithmeticCheckerRules.program (invoke BottomQuery [Var 0]) T HC HA) as D.
  unfold shift_term in D;rewrite invoke_rename in D;exact D.
Defined.
End ArithmeticTraceFiniteModel.
Print Assumptions ArithmeticTraceFiniteModel.trace_member.
Print Assumptions ArithmeticTraceFiniteModel.checker_member.
