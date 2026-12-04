(** Substitution of the bounded form of the original digit certificate. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticBoundedDigits ArithmeticDigitSubstitution.
Module ArithmeticBoundedDigitSubstitution.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Lemma bounded_digit_subst T b i x f : subst_formula f (digitF T b i x)=
  digitF (subst_term f T) (subst_term f b) (subst_term f i) (subst_term f x).
Proof. unfold digitF,BEx,body;cbn [subst_formula subst_term];rewrite !lift_shift,!lift3_subst;reflexivity. Qed.
Lemma bounded_digit_rename T b i x f : rename_formula f (digitF T b i x)=
  digitF (rename_term f T) (rename_term f b) (rename_term f i) (rename_term f x).
Proof.
  assert (HS:forall t f,rename_term (lift_rename f) (shift_term t)=shift_term (rename_term f t))
    by (intros;unfold shift_term;rewrite !rename_term_comp;reflexivity).
  unfold digitF,BEx,body;cbn [rename_formula rename_term];rewrite !HS,!lift3_rename;reflexivity.
Qed.
End ArithmeticBoundedDigitSubstitution.
Print Assumptions ArithmeticBoundedDigitSubstitution.bounded_digit_subst.
Print Assumptions ArithmeticBoundedDigitSubstitution.bounded_digit_rename.
