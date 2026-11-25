(** A fixed affine-exponential step cost iterates within one elementary
    expression. Neither the step count nor an ambient code becomes a tower height. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticDigitBounds ArithmeticCallBounds ArithmeticReplacementCodeBudget.
Module ArithmeticAffineIterationEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition value a e i:=ArithmeticReplacementCodeBudget.gain (Mul (Succ a) i) e.
Lemma value_rename a e i rho : rename_term rho (value a e i)=
 value (rename_term rho a) (rename_term rho e) (rename_term rho i).
Proof. reflexivity. Qed.
Lemma value_subst a e i sigma : subst_term sigma (value a e i)=
 value (subst_term sigma a) (subst_term sigma e) (subst_term sigma i).
Proof. reflexivity. Qed.
Definition initial G a e : derives G (Le e (value a e Zero)).
Proof. apply ArithmeticReplacementCodeBudget.input_lower. Defined.
Definition monotone G a e i j (HI:derives G (Le i j)) :
 derives G (Le (value a e i) (value a e j)).
Proof. apply ArithmeticReplacementCodeBudget.monotone,ArithmeticMultiplicationOrder.right_monotone;exact HI. Defined.
Definition step G a e i : derives G (Le
 (ArithmeticReplacementCodeBudget.gain a (value a e i)) (value a e (Succ i))).
Proof.
 eapply transitive;[apply ArithmeticReplacementCodeBudget.compose|].
 apply ArithmeticReplacementCodeBudget.monotone.
 eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
Defined.
Definition elementary G a e i : derives G (Le (value a e i)
 (Exp (Add (Succ e) (Mul (Succ a) i)))).
Proof.
 eapply right_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply ArithmeticProductComparison.monotone;
 [apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|apply reflexive].
Defined.
End ArithmeticAffineIterationEnvelope.
Print Assumptions ArithmeticAffineIterationEnvelope.step.
Print Assumptions ArithmeticAffineIterationEnvelope.elementary.
