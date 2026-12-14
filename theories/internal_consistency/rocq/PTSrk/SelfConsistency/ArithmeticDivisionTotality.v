(** Bounded quotient/remainder existence in the original EA calculus.
    The witnesses and their bounds are constructed by bounded induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticDigitSubstitution ArithmeticFormulaActions.
Module ArithmeticDivisionTotality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions.
Definition certificate T a q r := And (Eq T (Add (Mul a q) r)) (Le (Succ r) a).
Definition division T a := BEx T (BEx (shift_term T)
  (certificate (shift_term (shift_term T)) (shift_term (shift_term a)) (Var 1) (Var 0))).
Lemma division_subst s T a : subst_formula s (division T a)=division (subst_term s T) (subst_term s a).
Proof.
  unfold division,certificate,BEx;cbn [subst_formula subst_term lift_subst].
  rewrite !lift_shift;reflexivity.
Qed.
Lemma division_rename f T a : rename_formula f (division T a)=division (rename_term f T) (rename_term f a).
Proof.
  unfold division,certificate,BEx;cbn [rename_formula rename_term lift_rename].
  rewrite !rename_shift;reflexivity.
Qed.
Definition introduce G T a q r (HQ:derives G (Le q T)) (HR:derives G (Le r T))
  (HE:derives G (Eq T (Add (Mul a q) r))) (HB:derives G (Le (Succ r) a)) :
  derives G (division T a).
Proof.
  apply (ex_intro _ _ q);cbn [inst subst_formula subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[exact HQ|].
  apply (ex_intro _ _ r);cbn [inst subst_formula subst_term replace_zero lift_subst certificate].
  rewrite !instantiate_shift_term;repeat apply and_intro;try assumption.
  all: rewrite ?lift_shift,?instantiate_shift_term;assumption.
Defined.
Definition zero_case G a (HA:derives G (Le (Succ Zero) a)) : derives G (division Zero a).
Proof.
  apply (introduce _ _ _ Zero Zero);try apply zero;[|exact HA].
  apply symmetry;eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_zero|apply arithmetic,multiplication_zero].
Defined.
Definition increment G T a q r
  (HQ:derives G (Le q T)) (HR:derives G (Le r T))
  (HE:derives G (Eq T (Add (Mul a q) r))) (HB:derives G (Le (Succ r) a)) :
  derives G (division (Succ T) a).
Proof.
  eapply or_elim;[apply discrete;exact HB| |].
  - apply (introduce _ _ _ (Succ q) Zero).
    + apply successor_monotone,under;exact HQ.
    + apply zero.
    + eapply ArithmeticEquality.transitivity;[apply successor,under;exact HE|].
      eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,addition_successor|].
      eapply ArithmeticEquality.transitivity;[apply addition_right,here|].
      eapply ArithmeticEquality.transitivity;[apply symmetry;apply arithmetic,multiplication_successor|].
      apply symmetry;apply arithmetic,addition_zero.
    + eapply ArithmeticOrderDeductions.transitive;[apply successor_monotone,zero|apply under;exact HB].
  - apply (introduce _ _ _ q (Succ r)).
    + apply successor_right,under;exact HQ.
    + apply successor_monotone,under;exact HR.
    + eapply ArithmeticEquality.transitivity;[apply successor,under;exact HE|].
      apply symmetry;apply arithmetic,addition_successor.
    + apply here.
Defined.
Definition total_all a : derives [] (All (Imp (Le (Succ Zero) (shift_term a))
  (division (Var 0) (shift_term a)))).
Proof.
  apply induct;[unfold division,certificate;repeat constructor| |].
  - cbn [inst subst_formula subst_term];rewrite division_subst,!instantiate_shift_term.
    apply imp_intro,zero_case,here.
  - apply all_intro,imp_intro;cbn [subst_formula subst_term next_subst];rewrite division_subst,!next_shift.
    apply imp_intro.
    eapply ex_elim;[eapply imp_elim;[apply under,here|apply here]|].
    eapply ex_elim;[eapply and_right;apply here|].
    unfold shift_formula;rewrite !division_rename;cbn [rename_formula rename_term].
    match goal with |-derives ?G _=>
      change (derives G (division (Succ (Var 2)) (shift_term (shift_term (shift_term a))))) end.
    apply (increment _ _ _ (Var 1) (Var 0)).
    + eapply and_left;apply under,here.
    + eapply and_left;apply here.
    + eapply and_left;eapply and_right;apply here.
    + eapply and_right;eapply and_right;apply here.
Defined.
Definition total G T a (HA:derives G (Le (Succ Zero) a)) : derives G (division T a).
Proof.
  pose proof (all_elim G _ T (closed G _ (total_all a))) as D.
  cbn [inst subst_formula subst_term replace_zero] in D;rewrite division_subst,!instantiate_shift_term in D.
  exact (imp_elim _ _ _ D HA).
Defined.
End ArithmeticDivisionTotality.
Print Assumptions ArithmeticDivisionTotality.total.
