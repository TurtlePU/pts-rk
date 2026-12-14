(** Bounded original context-extension view, retaining its parent length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts.
Module ArithmeticContextViewSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition extension B R n g a:=BEx B
  (And (Eq (shift_term n) (Succ (Var 0)))
    (And (fact (shift_term R) (Succ (shift_term B)) Context [Var 0;shift_term g])
      (fact (shift_term R) (Succ (shift_term B)) Scope [Var 0;shift_term a]))).
Lemma extension_bounded B R n g a : bounded (extension B R n g a).
Proof. apply bounded_ex,bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma extension_rename B R n g a f : rename_formula f (extension B R n g a)=
  extension (rename_term f B) (rename_term f R) (rename_term f n) (rename_term f g) (rename_term f a).
Proof. unfold extension,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma extension_subst B R n g a s : subst_formula s (extension B R n g a)=
  extension (subst_term s B) (subst_term s R) (subst_term s n) (subst_term s g) (subst_term s a).
Proof. unfold extension,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G B R n g a m (HM:derives G (Le m B)) (HE:derives G (Eq n (Succ m)))
  (HG:derives G (fact R (Succ B) Context [m;g])) (HA:derives G (fact R (Succ B) Scope [m;a])) :
  derives G (extension B R n g a).
Proof.
  apply (ex_intro _ _ m);cbn [inst subst_formula subst_term replace_zero];rewrite !fact_subst;
    cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[exact HM|apply and_intro;[exact HE|apply and_intro;assumption]].
Defined.
End ArithmeticContextViewSyntax.
Print Assumptions ArithmeticContextViewSyntax.introduce.
