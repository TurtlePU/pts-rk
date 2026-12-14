(** The ORIGINAL predicate-only trace admits bounded clause induction with
    its own witness bound. Concrete semantic clause laws remain mandatory. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticDomainDeductions ArithmeticTraceSyntax ArithmeticTableDigits ArithmeticProgramTrace
  ArithmeticClauseFormula ArithmeticRowValidity ArithmeticEarlierValidity ArithmeticClauseWitnessBounds
  ArithmeticBoundedTraceElimination ArithmeticBoundedClauseSyntax ArithmeticBoundedTableInduction
  ArithmeticDigitSubstitution ArithmeticTraceInputBounds.
Module ArithmeticBoundedTraceInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticTableDigits.ArithmeticTableDigits
  ArithmeticProgramTrace.ArithmeticProgramTrace ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticRowValidity.ArithmeticRowValidity ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticClauseWitnessBounds.ArithmeticClauseWitnessBounds ArithmeticBoundedTraceElimination.ArithmeticBoundedTraceElimination
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedTableInduction.ArithmeticBoundedTableInduction
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticTraceInputBounds.ArithmeticTraceInputBounds.
Definition row_block G P (H:derives G (bounded_functional 3
  (lift_rename (lift_rename (lift_rename S)))
  (TAll 0 (TOr (TEq (Var 0) (Var 1)) (program_formula P (Var 3) (Var 2) (Var 0)))))) :
  derives G (rows P (Var 3) (Var 2) (Var 1) (Var 0)).
Proof.
  pose proof (fresh_all G _ H) as D.
  apply all_intro,imp_intro.
  eapply or_elim;[eapply imp_elim;[apply under;exact D|apply here]| |].
  - apply or_left;eapply and_right;apply here.
  - apply or_right;match goal with |-derives ?C _=>change (derives C
      (certificates P (Var 4) (Var 3) (Var 2) (Var 0))) end.
    pose proof (certificates_exact P 4
      (lift_rename (lift_rename (lift_rename (lift_rename S)))) (Var 3) (Var 2) (Var 0)) as E.
    cbn [rename_term lift_rename] in E;rewrite <-E.
    apply program_eliminate,here.
Defined.
Ltac carry_law H name := match goal with |-derives (?A::?G) _=>
  pose proof (under _ A _ (renaming _ _ S H)) as name;rewrite laws_rename in name end.
Definition trace_eliminate G I P x (HI:bounded I) (HL:derives G (program_law I (Var 0) P))
  (HT:derives G (bounded_functional 0 S (trace P x))) : derives G (inst (shift_term x) I).
Proof.
  eapply ex_elim;[exact HT|];carry_law HL H1.
  eapply ex_elim;[eapply and_right;apply here|];carry_law H1 H2.
  eapply ex_elim;[eapply and_right;apply here|];carry_law H2 H3.
  repeat rewrite <-instantiate_shift.
  rewrite shifts3.
  eapply use_earlier with (T:=Var 2) (b:=Var 1) (i:=Var 0).
  - eapply table_induction.
    + apply rename_bounded,rename_bounded,rename_bounded;exact HI.
    + exact H3.
    + apply row_block;eapply and_left;eapply and_right;apply here.
    + eapply and_left;apply under,under,here.
  - match goal with |-derives ?C _=>
      assert (D:derives C (bounded_functional 3 (lift_rename (lift_rename (lift_rename S)))
        (earlier (Var 2) (Var 1) (Var 0) (up3 x)))) by
        (eapply and_right;eapply and_right;apply here);
      pose proof (forget _ _ _ _ D) as E end.
    rewrite earlier_rename,lift3_rename in E;exact E.
Defined.
Definition predicate_trace_eliminate G I P x (HI:bounded I)
  (HL:derives G (program_law I (Var 0) P)) (HT:derives G (embed (predicate_trace P x))) :
  derives G (inst (shift_term x) I).
Proof. eapply trace_eliminate;[exact HI|exact HL|apply eliminate;exact HT]. Defined.
End ArithmeticBoundedTraceInvariant.
Print Assumptions ArithmeticBoundedTraceInvariant.trace_eliminate.
Print Assumptions ArithmeticBoundedTraceInvariant.predicate_trace_eliminate.
