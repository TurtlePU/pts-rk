(** The actual shifted list and scoped binder extension for an environment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticArgumentPruning ArithmeticBinaryConstructors
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram.
Module ArithmeticLiftedEnvironmentSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Definition lifted F:=binary GExtend F (unary TVar (nc 0)).
Lemma lifted_rename F f : rename_term f (lifted F)=lifted (rename_term f F).
Proof. unfold lifted;rewrite binary_rename,unary_rename;reflexivity. Qed.
Lemma lifted_subst F s : subst_term s (lifted F)=lifted (subst_term s F).
Proof. reflexivity. Qed.
Definition certificate W T n k E:=BEx W (And
  (fact (shift_term T) (Succ (shift_term W)) (slot EnvShift) [shift_term E;Var 0])
  (fact (shift_term T) (Succ (shift_term W)) (slot EnvScope)
    [Succ (shift_term n);Succ (shift_term k);lifted (Var 0)])).
Lemma certificate_bounded W T n k E : bounded (certificate W T n k E).
Proof. apply bounded_ex,bounded_and;apply fact_bounded. Qed.
Lemma certificate_rename W T n k E f : rename_formula f (certificate W T n k E)=
  certificate (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f E).
Proof. unfold certificate,BEx;cbn [rename_formula rename_term];rewrite !fact_rename,!rename_shift;
  cbn [map rename_term lift_rename];rewrite !rename_shift,lifted_rename;reflexivity. Qed.
Lemma certificate_subst W T n k E s : subst_formula s (certificate W T n k E)=
  certificate (subst_term s W) (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s E).
Proof. unfold certificate,BEx;cbn [subst_formula subst_term];rewrite !fact_subst,!lift_shift;
  cbn [map subst_term lift_subst];rewrite !lift_shift,lifted_subst;reflexivity. Qed.
Definition introduce G W T n k E F (HP:derives G (fact T (Succ W) (slot EnvShift) [E;F]))
  (HS:derives G (fact T (Succ W) (slot EnvScope) [Succ n;Succ k;lifted F])) : derives G (certificate W T n k E).
Proof.
  apply (ex_intro _ _ F);cbn [inst subst_formula subst_term replace_zero].
  rewrite !fact_subst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term,lifted_subst.
  apply and_intro;[apply reflects;exact (field_bound G T (Succ W) (slot EnvShift) [E;F] 1 HP)|].
  apply and_intro;assumption.
Defined.
End ArithmeticLiftedEnvironmentSyntax.
Print Assumptions ArithmeticLiftedEnvironmentSyntax.introduce.
