(** Finite truth tables for arbitrary bounded arithmetic predicates, derived
    by bounded collection and the original classical logical rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions
  ArithmeticFormulaSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution
  ArithmeticFiniteChoiceSyntax ArithmeticFiniteChoice ArithmeticFiniteChoiceRows ArithmeticFiniteChoiceConstruction
  ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates ArithmeticDigitUniqueness.
Module ArithmeticFiniteComprehension.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax
  ArithmeticFiniteChoiceRows.ArithmeticFiniteChoiceRows ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates.ArithmeticDigitCertificates.
Definition one := Succ Zero.
Definition two := Succ one.
Definition bits A := Or (And (Eq (Var 0) one) (shift_formula A))
  (And (Eq (Var 0) Zero) (Not (shift_formula A))).
Definition member T i := digitF T two i one.
Lemma remove_shift A t : subst_formula (replace_zero t) (shift_formula A)=A.
Proof. unfold shift_formula;rewrite subst_rename_formula;apply subst_formula_identity. Qed.
Lemma lift_shift_formula A s : subst_formula (lift_subst s) (shift_formula A)=shift_formula (subst_formula s A).
Proof.
  unfold shift_formula;rewrite subst_rename_formula,rename_subst_formula;apply subst_formula_ext;reflexivity.
Qed.
Lemma bits_bounded A : bounded A->bounded (bits A).
Proof. intro H;unfold bits,Not;repeat constructor;apply rename_bounded,H. Qed.
Lemma value_bits A i x : value_at (bits A) i x=
  Or (And (Eq x one) (inst i A)) (And (Eq x Zero) (Not (inst i A))).
Proof.
  unfold value_at,bits,Not;cbn [subst_formula subst_term lift_subst replace_zero one].
  rewrite lift_shift_formula;cbn [subst_formula];rewrite remove_shift;reflexivity.
Qed.
Definition offers_bits G A n : derives G (offers (bits A) one n).
Proof.
  apply all_intro,imp_intro,imp_intro;eapply or_elim;[apply classical with (A:=A)| |].
  - apply (ex_intro _ _ one);cbn [inst BEx bits subst_formula subst_term replace_zero one].
    rewrite remove_shift;apply and_intro;[apply reflexive|apply or_left,and_intro;[apply eq_reflexivity|apply here]].
  - apply (ex_intro _ _ Zero);cbn [inst BEx bits Not subst_formula subst_term replace_zero one].
    rewrite remove_shift;apply and_intro;[apply zero|apply or_right,and_intro;[apply eq_reflexivity|apply here]].
Defined.
Definition construct G A n (HA:bounded A) : derives G (collection (bits A) one n).
Proof. apply ArithmeticFiniteChoice.total;[apply bits_bounded;exact HA|apply offers_bits]. Defined.
Definition value_equality G T b i x y (E:derives G (Eq x y)) (H:derives G (digitF T b i x)) :
  derives G (digitF T b i y).
Proof.
  pose proof (eq_subst G x y (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0))) as D.
  unfold inst in D;rewrite !bounded_digit_subst in D;cbn [subst_term replace_zero] in D.
  rewrite !instantiate_shift_term in D;exact (D E H).
Defined.
Definition decode G P T i x (HD:derives G (digitF T two i x))
  (HB:derives G (Or (And (Eq x one) P) (And (Eq x Zero) (Not P)))) :
  derives G (Iff (member T i) P).
Proof.
  eapply or_elim;[exact HB| |].
  - apply and_intro;apply imp_intro.
    + eapply and_right;apply under,here.
    + eapply value_equality;[eapply and_left;apply under,here|apply under,under;exact HD].
  - apply and_intro;apply imp_intro;apply false_elim.
    + eapply imp_elim;[apply arithmetic,successor_nonzero|].
      eapply ArithmeticEquality.transitivity.
      * apply symmetry;apply ArithmeticDigitUniqueness.unique with (T:=T) (b:=two) (i:=i).
        -- apply forget_bounds,under,under;exact HD.
        -- apply forget_bounds,here.
      * eapply and_left;apply under,here.
    + eapply imp_elim;[eapply and_right;apply under,here|apply here].
Defined.
End ArithmeticFiniteComprehension.
Print Assumptions ArithmeticFiniteComprehension.construct.
Print Assumptions ArithmeticFiniteComprehension.decode.
