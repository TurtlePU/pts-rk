(** Literal finite-set membership under substitution, and EA use of its
    exact bounded Separation certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticFormulaActions
  ArithmeticInductionSyntax ArithmeticFiniteChoiceSyntax ArithmeticFiniteComprehension ArithmeticFiniteSets
  ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution ArithmeticPrefixRules.
Module ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticFiniteChoiceSyntax.ArithmeticFiniteChoiceSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
  ArithmeticDigitSubstitution.ArithmeticDigitSubstitution.
Definition capacity n := Exp (Mul two n).
Lemma member_subst T i s : subst_formula s (member T i)=member (subst_term s T) (subst_term s i).
Proof. unfold member;rewrite bounded_digit_subst;reflexivity. Qed.
Lemma member_rename T i f : rename_formula f (member T i)=member (rename_term f T) (rename_term f i).
Proof. unfold member;rewrite bounded_digit_rename;reflexivity. Qed.
Lemma realizes_subst A T n s : subst_formula s (realizes A T n)=
  realizes (subst_formula (lift_subst s) A) (subst_term s T) (subst_term s n).
Proof.
  unfold realizes;rewrite before_subst;cbn [Iff subst_formula];rewrite member_subst,lift_shift;reflexivity.
Qed.
Lemma realizes_rename A T n f : rename_formula f (realizes A T n)=
  realizes (rename_formula (lift_rename f) A) (rename_term f T) (rename_term f n).
Proof.
  unfold realizes;rewrite before_rename;cbn [Iff rename_formula];rewrite member_rename,rename_shift;reflexivity.
Qed.
Definition use_member G A T n i (H:derives G (realizes A T n)) (HI:derives G (Le (Succ i) n)) :
  derives G (Iff (member T i) (inst i A)).
Proof.
  pose proof (ArithmeticPrefixRules.use_row G _ n i H HI) as D.
  cbn [inst Iff subst_formula] in D;rewrite member_subst in D;cbn [subst_term replace_zero] in D.
  rewrite !instantiate_shift_term in D;exact D.
Defined.
Lemma substitution_bounded A (H:bounded A) : forall s,bounded (subst_formula s A).
Proof.
  induction H;intro sigma;cbn [subst_formula];try constructor;auto.
  - cbn [BAll subst_formula subst_term];rewrite lift_shift;apply bounded_all,IHbounded.
  - cbn [BEx subst_formula subst_term];rewrite lift_shift;apply bounded_ex,IHbounded.
Qed.
End ArithmeticFiniteSetActions.
Print Assumptions ArithmeticFiniteSetActions.use_member.
Print Assumptions ArithmeticFiniteSetActions.substitution_bounded.
