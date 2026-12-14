(** A bounded invariant for an ORIGINAL arithmetic table row. Any supplied
    digit certificate retrieves the same invariant; a proved row value establishes
    it for every accepted reference to that row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticTableDigits ArithmeticTraceSyntax ArithmeticBoundedDigits
  ArithmeticDigitSubstitution ArithmeticBoundedDigitSubstitution ArithmeticDigitCertificates ArithmeticDigitUniqueness.
Module ArithmeticRowValidity.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticTraceSyntax.ArithmeticTraceSyntax
  ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticDigitCertificates.ArithmeticDigitCertificates ArithmeticDigitUniqueness.ArithmeticDigitUniqueness.
Definition valid I T b i:=BAll T (Imp (digitF (shift_term T) (shift_term b) (shift_term i) (Var 0)) I).
Lemma valid_bounded I T b i : bounded I->bounded (valid I T b i).
Proof. intro H;apply bounded_all,bounded_imp;[apply digit_bounded|exact H]. Qed.
Lemma valid_rename I T b i f : rename_formula f (valid I T b i)=
  valid (rename_formula (lift_rename f) I) (rename_term f T) (rename_term f b) (rename_term f i).
Proof. unfold valid,BAll;cbn [rename_formula rename_term];rewrite bounded_digit_rename,!rename_shift;reflexivity. Qed.
Definition retrieve G I T b i x (H:derives G (valid I T b i))
  (K:derives G (functional (digit_formula T b i x))) : derives G (inst x I).
Proof.
  pose proof (all_elim G _ x H) as HP.
  cbn [inst subst_formula subst_term replace_zero] in HP.
  rewrite bounded_digit_subst,!instantiate_shift_term in HP;cbn [subst_term replace_zero] in HP.
  pose proof (bounded_certificate G T b i x K) as HC.
  exact (imp_elim _ _ _ (imp_elim _ _ _ HP (and_right _ _ _ HC)) (and_left _ _ _ HC)).
Defined.
Definition introduce G I T b i x (H:derives G (functional (digit_formula T b i x)))
  (K:derives G (inst x I)) : derives G (valid I T b i).
Proof.
  pose proof (renaming G _ S H) as HD;rewrite digit_rename in HD.
  pose proof (renaming G _ S K) as HI.
  apply all_intro,imp_intro,imp_intro.
  match goal with |-derives ?C _=>pose proof (eq_subst C (shift_term x) (Var 0) (insert I)) as E end.
  rewrite instantiate_shift,inst_insert,row_zero in E;apply E.
  - eapply unique;[relax HD|apply forget_bounds,here].
  - relax HI.
Defined.
End ArithmeticRowValidity.
Print Assumptions ArithmeticRowValidity.valid_bounded.
Print Assumptions ArithmeticRowValidity.retrieve.
Print Assumptions ArithmeticRowValidity.introduce.
