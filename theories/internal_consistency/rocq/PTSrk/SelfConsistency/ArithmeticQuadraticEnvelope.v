(** A fixed elementary envelope for repeated quadratic growth. The iteration
    count occurs in an ordinary exponential, not as a tower height. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticProductComparison
 ArithmeticFormulaActions ArithmeticCallBounds.
Module ArithmeticQuadraticEnvelope.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition value b i:=Exp (Mul b (Exp i)).
Lemma value_rename b i rho : rename_term rho (value b i)=value (rename_term rho b) (rename_term rho i).
Proof. reflexivity. Qed.
Lemma value_subst b i sigma : subst_term sigma (value b i)=value (subst_term sigma b) (subst_term sigma i).
Proof. reflexivity. Qed.
Definition initial G b : derives G (Eq (value b Zero) (Exp b)).
Proof. apply exponential;eapply transitivity;
 [apply multiplication_right;apply arithmetic,exponent_zero|apply ArithmeticMultiplicationLaws.one_right]. Defined.
Definition square G b i : derives G (Eq (Mul (value b i) (value b i)) (value b (Succ i))).
Proof.
 eapply transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential,symmetry;eapply transitivity;
 [apply multiplication_right;apply arithmetic,exponent_successor|apply ArithmeticMultiplicationLaws.distribute_right].
Defined.
Definition monotone G b c i j (HB:derives G (Le b c)) (HI:derives G (Le i j)) :
 derives G (Le (value b i) (value c j)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;
 [exact HB|apply ArithmeticExponentLaws.monotone;exact HI]. Defined.
Definition step G b i x y (HX:derives G (Le x (value b i)))
 (HY:derives G (Le y (Mul x x))) : derives G (Le y (value b (Succ i))).
Proof. eapply transitive;[exact HY|].
 eapply right_equality;[apply square|apply ArithmeticProductComparison.monotone;exact HX]. Defined.
Definition elementary_bound G b i : derives G (Le (value b i) (Exp (Exp (Add b i)))).
Proof.
 apply ArithmeticExponentLaws.monotone.
 eapply right_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply ArithmeticProductComparison.monotone;
 [apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|apply reflexive].
Defined.
End ArithmeticQuadraticEnvelope.
Print Assumptions ArithmeticQuadraticEnvelope.step.
Print Assumptions ArithmeticQuadraticEnvelope.elementary_bound.
