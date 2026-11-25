(** An actual EA deduction of bounded-invariant soundness for the ORIGINAL
    arithmetic trace. Concrete clause laws remain to be constructed for each
    application; native program truth never fills that premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticTraceSyntax ArithmeticTableDigits ArithmeticProgramTrace ArithmeticRowValidity
  ArithmeticEarlierValidity ArithmeticClauseInvariant ArithmeticClauseRenaming ArithmeticTableInduction.
Module ArithmeticTraceInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticProgramTrace.ArithmeticProgramTrace
  ArithmeticRowValidity.ArithmeticRowValidity ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticTableInduction.ArithmeticTableInduction.
Ltac carry_law H name := match goal with |-derives (?A::?G) _=>
  pose proof (under _ A _ (renaming _ _ S H)) as name;rewrite program_rename in name end.
Definition trace_eliminate G I P x (HI:bounded I) (HL:derives G (program_law I P))
  (HT:derives G (functional (trace P x))) : derives G (inst x I).
Proof.
  eapply ex_elim;[exact HT|];carry_law HL H1.
  eapply ex_elim;[apply here|];carry_law H1 H2.
  eapply ex_elim;[apply here|];carry_law H2 H3.
  repeat rewrite <-instantiate_shift.
  replace (shift_term (shift_term (shift_term x))) with (up3 x)
    by (unfold shift_term,up3;rewrite !rename_term_comp;reflexivity).
  eapply use_earlier with (T:=Var 2) (b:=Var 1) (i:=Var 0).
  - eapply table_induction.
    + apply rename_bounded,rename_bounded,rename_bounded;exact HI.
    + exact H3.
    + eapply and_left;apply here.
  - eapply and_right;apply here.
Defined.
Definition trace_soundness I P x (HI:bounded I) : derives []
  (Imp (program_law I P) (Imp (functional (trace P x)) (inst x I))).
Proof. apply imp_intro,imp_intro;eapply trace_eliminate;[exact HI|apply under,here|apply here]. Defined.
End ArithmeticTraceInvariant.
Print Assumptions ArithmeticTraceInvariant.trace_eliminate.
Print Assumptions ArithmeticTraceInvariant.trace_soundness.
