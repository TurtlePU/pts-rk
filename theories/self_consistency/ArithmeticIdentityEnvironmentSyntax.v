(** A constructed identity environment carries its actual scope certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticIdentityEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition certificate W T n:=BEx W (And
  (fact (shift_term T) (Succ (shift_term W)) (slot Identity) [shift_term n;Var 0])
  (fact (shift_term T) (Succ (shift_term W)) (slot EnvScope) [shift_term n;shift_term n;Var 0])).
Lemma certificate_bounded W T n : bounded (certificate W T n).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename W T n f : rename_formula f (certificate W T n)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst W T n s : subst_formula s (certificate W T n)=
  certificate (subst_term s W) (subst_term s T) (subst_term s n).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W T n E (HI:derives G (fact T (Succ W) (slot Identity) [n;E]))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [n;n;E])) : derives G (certificate W T n).
Proof.
  apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero].
  rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[apply reflects;exact (field_bound G T (Succ W) (slot Identity) [n;E] 1 HI)|].
  apply and_intro;assumption.
Defined.
End ArithmeticIdentityEnvironmentSyntax.
Print Assumptions ArithmeticIdentityEnvironmentSyntax.introduce.
