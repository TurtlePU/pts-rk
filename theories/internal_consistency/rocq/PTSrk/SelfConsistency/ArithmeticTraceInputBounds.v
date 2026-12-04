(** The literal predicate trace bounds its queried label and its proof-code
    parameter. These bounds are deductions, not native parser correctness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
  ArithmeticTraceSyntax ArithmeticClauseFormula ArithmeticProgramTrace ArithmeticDigitSubstitution
  ArithmeticDigitCertificates ArithmeticTableDigits ArithmeticBoundedTraceElimination
  ArithmeticCheckerArithmetization ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCallBounds ArithmeticCallSyntax.
Module ArithmeticTraceInputBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticProgramTrace.ArithmeticProgramTrace
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticDigitCertificates.ArithmeticDigitCertificates
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedTraceElimination.ArithmeticBoundedTraceElimination
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax.
Lemma earlier_rename T b n x f : rename_formula f (functional (earlier T b n x))=
  functional (earlier (rename_term f T) (rename_term f b) (rename_term f n) (rename_term f x)).
Proof. unfold earlier;cbn [functional rename_formula rename_term];rewrite digit_rename,!rename_shift;reflexivity. Qed.
Lemma shifts3 t : shift_term (shift_term (shift_term t))=up3 t.
Proof. unfold shift_term,up3;rewrite !rename_term_comp;reflexivity. Qed.
Definition earlier_bound G T b n x W (H:derives G (functional (earlier T b n x)))
  (HT:derives G (Le T W)) : derives G (Le x W).
Proof.
  pose proof (renaming _ _ S HT) as K.
  eapply ex_elim;[exact H|].
  eapply transitive;[eapply and_right;apply bounded_certificate;eapply and_right;apply here|apply under;exact K].
Defined.
Definition query_bound G P x (H:derives G (bounded_functional 0 S (trace P x))) :
  derives G (Le (shift_term x) (Var 0)).
Proof.
  eapply ex_elim;[exact H|].
  eapply ex_elim;[eapply and_right;apply here|].
  eapply ex_elim;[eapply and_right;apply here|].
  match goal with |-derives ?C _=>
    assert (HD:derives C (bounded_functional 3 (lift_rename (lift_rename (lift_rename S)))
      (earlier (Var 2) (Var 1) (Var 0) (up3 x)))) by
      (eapply and_right;eapply and_right;apply here);
    pose proof (forget _ _ _ _ HD) as HE;
    change (derives C (Le (shift_term (shift_term (shift_term (shift_term x)))) (Var 3))) end.
  rewrite shifts3.
  rewrite earlier_rename,lift3_rename in HE;cbn [rename_term lift_rename] in HE.
  eapply earlier_bound;[exact HE|eapply and_left;apply under,under,here].
Defined.
Definition predicate_query_bound G P x (H:derives G (embed (predicate_trace P x))) :
  derives G (Le (shift_term x) (Var 0)).
Proof. eapply query_bound,eliminate;exact H. Defined.
Definition checker_parameter_bound G (H:derives G (embed ArithmeticCheckerArithmetization.A)) :
  derives G (Le (Var 1) (Var 0)).
Proof.
  pose proof (predicate_query_bound G ArithmeticCheckerRules.program (invoke BottomQuery [Var 0]) H) as D.
  unfold shift_term in D;rewrite invoke_rename in D;cbn [map rename_term] in D.
  eapply transitive;[apply ArithmeticCallBounds.call_field with (op:=BottomQuery) (xs:=[Var 1]) (n:=0)|exact D].
Defined.
End ArithmeticTraceInputBounds.
Print Assumptions ArithmeticTraceInputBounds.query_bound.
Print Assumptions ArithmeticTraceInputBounds.checker_parameter_bound.
