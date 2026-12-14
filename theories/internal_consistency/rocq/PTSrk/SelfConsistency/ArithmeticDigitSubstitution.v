(** The literal digit formula commutes with substitution and renaming. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality
  ArithmeticTableDigits ArithmeticTraceSyntax.
Module ArithmeticDigitSubstitution.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Lemma rename_subst_term t : forall f g,rename_term f (subst_term g t)=
  subst_term (fun i=>rename_term f (g i)) t.
Proof. induction t;intros;cbn [rename_term subst_term];f_equal;auto. Qed.
Lemma lift_shift t f : subst_term (lift_subst f) (shift_term t)=shift_term (subst_term f t).
Proof. unfold shift_term;rewrite subst_rename_term,rename_subst_term;reflexivity. Qed.
Lemma lift3_subst t f : subst_term (lift_subst (lift_subst (lift_subst f))) (up3 t)=up3 (subst_term f t).
Proof.
  unfold up3;rewrite subst_rename_term,rename_subst_term.
  apply subst_term_ext;intro i.
  change (shift_term (shift_term (shift_term (f i)))=rename_term (fun j=>3+j) (f i)).
  unfold shift_term;rewrite !rename_term_comp;reflexivity.
Qed.
Lemma lift3_rename t f : rename_term (lift_rename (lift_rename (lift_rename f))) (up3 t)=up3 (rename_term f t).
Proof. unfold up3;rewrite !rename_term_comp;apply rename_term_ext;reflexivity. Qed.
Lemma digit_subst T b i x f : subst_formula f (functional (digit_formula T b i x))=
  functional (digit_formula (subst_term f T) (subst_term f b) (subst_term f i) (subst_term f x)).
Proof. unfold digit_formula;cbn [functional subst_formula subst_term];rewrite !lift3_subst;reflexivity. Qed.
Lemma digit_rename T b i x f : rename_formula f (functional (digit_formula T b i x))=
  functional (digit_formula (rename_term f T) (rename_term f b) (rename_term f i) (rename_term f x)).
Proof. unfold digit_formula;cbn [functional rename_formula rename_term];rewrite !lift3_rename;reflexivity. Qed.
End ArithmeticDigitSubstitution.
Print Assumptions ArithmeticDigitSubstitution.digit_subst.
Print Assumptions ArithmeticDigitSubstitution.digit_rename.
