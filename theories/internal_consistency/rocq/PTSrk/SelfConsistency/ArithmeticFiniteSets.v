(** Finite bounded Separation in EA, represented by the literal digit formula.
    The resulting table has exactly the requested members below n. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaSubstitution ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticFiniteChoiceSyntax ArithmeticFiniteComprehension ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
  ArithmeticDigitSubstitution.
Module ArithmeticFiniteSets.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition realizes A T n := before (Iff (member (shift_term T) (Var 0)) A) n.
Definition subset A n := BEx (Exp (Mul two n)) (realizes (insert A) (Var 0) (shift_term n)).
Lemma insert2_shift A : rename_formula (lift_rename (lift_rename S)) (shift_formula A)=shift_formula (insert A).
Proof.
  unfold insert,shift_formula;rewrite !rename_formula_comp;apply rename_formula_ext;intros [|i];reflexivity.
Qed.
Lemma bits_insert A : insert2 (bits A)=bits (insert A).
Proof. unfold insert2,bits,Not;cbn [rename_formula rename_term one];rewrite insert2_shift;reflexivity. Qed.
Definition rows_realize G A T n (H:derives G (rows (bits A) T two one n)) :
  derives G (realizes A T n).
Proof.
  pose proof (fresh_all G _ H) as D.
  apply all_intro,imp_intro,imp_intro.
  eapply ex_elim;[eapply imp_elim;[eapply imp_elim;[relax D|apply under,here]|apply here]|].
  unfold shift_formula,member;cbn [Iff rename_formula];rewrite !bounded_digit_rename;cbn [rename_term one two].
  apply decode with (x:=Var 0).
  - eapply and_left;eapply and_right;apply here.
  - eapply and_right;eapply and_right;apply here.
Defined.
Definition separation G A n (HA:bounded A) : derives G (subset A n).
Proof.
  eapply ex_elim;[exact (construct G A n HA)|].
  rewrite bits_insert.
  apply fresh_exists,and_intro;[eapply and_left;apply here|].
  apply rows_realize;eapply and_right;eapply and_right;apply here.
Defined.
Lemma realizes_bounded A T n : bounded A->bounded (realizes A T n).
Proof. intro H;unfold realizes,before,Iff;repeat first [apply digit_bounded|constructor|assumption]. Qed.
Lemma subset_bounded A n : bounded A->bounded (subset A n).
Proof. intro H;unfold subset;apply bounded_ex,realizes_bounded,rename_bounded,H. Qed.
End ArithmeticFiniteSets.
Print Assumptions ArithmeticFiniteSets.rows_realize.
Print Assumptions ArithmeticFiniteSets.separation.
