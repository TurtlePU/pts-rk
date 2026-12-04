(** Scoped single-variable environments for the actual beta operation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticSingleEnvironmentSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition certificate W T n u:=BEx W (And
  (fact (shift_term T) (Succ (shift_term W)) (slot Push) [Zero;shift_term n;shift_term u;Var 0])
  (fact (shift_term T) (Succ (shift_term W)) (slot EnvScope) [shift_term n;Succ (shift_term n);Var 0])).
Lemma certificate_bounded W T n u : bounded (certificate W T n u).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename W T n u f : rename_formula f (certificate W T n u)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Lemma certificate_subst W T n u s : subst_formula s (certificate W T n u)=
  certificate (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s u).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift;reflexivity. Qed.
Definition introduce G W T n u E (HP:derives G (fact T (Succ W) (slot Push) [Zero;n;u;E]))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [n;Succ n;E])) : derives G (certificate W T n u).
Proof.
  apply (ex_intro _ _ E);cbn [inst subst_formula subst_term replace_zero].
  rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term.
  apply and_intro;[apply reflects;exact (field_bound G T (Succ W) (slot Push) [Zero;n;u;E] 3 HP)|].
  apply and_intro;assumption.
Defined.
End ArithmeticSingleEnvironmentSyntax.
Print Assumptions ArithmeticSingleEnvironmentSyntax.introduce.
