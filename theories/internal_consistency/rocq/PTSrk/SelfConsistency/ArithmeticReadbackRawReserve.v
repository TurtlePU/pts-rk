(** A single geometric reserve pays for successive raw updates without
    growing the helper models. Counts use a changing logarithm; raw codes use
    a changing affine exponent. The shared rate and reserve remain fixed. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws
 ArithmeticExponentialSlack ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticRawExponentBudget ArithmeticReplacementCodeBudget ArithmeticReadbackRecursionFuel ArithmeticReadbackMassDegree.
Module ArithmeticReadbackRawReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition load r x k:=Mul x (Exp (Mul r k)).
Definition reserve r x k B:=Le (load r x k) B.
Lemma load_rename r x k f : rename_term f (load r x k)=load (rename_term f r) (rename_term f x) (rename_term f k).
Proof. reflexivity. Qed.
Lemma load_subst r x k f : subst_term f (load r x k)=load (subst_term f r) (subst_term f x) (subst_term f k).
Proof. reflexivity. Qed.
Lemma reserve_rename r x k B f : rename_formula f (reserve r x k B)=reserve (rename_term f r) (rename_term f x) (rename_term f k) (rename_term f B).
Proof. reflexivity. Qed.
Lemma reserve_subst r x k B f : subst_formula f (reserve r x k B)=reserve (subst_term f r) (subst_term f x) (subst_term f k) (subst_term f B).
Proof. reflexivity. Qed.
Definition monotone G r x y k h (HX:derives G (Le x y)) (HK:derives G (Le k h)) :
 derives G (Le (load r x k) (load r y h)).
Proof. apply ArithmeticProductComparison.monotone;[exact HX|apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone;exact HK]. Defined.
Definition input G r x k : derives G (Le x (load r x k)).
Proof. apply ArithmeticRawExponentBudget.factor_right,ArithmeticDigitBounds.positive. Defined.
Definition current G r x k B (HR:derives G (reserve r x k B)) : derives G (Le x B).
Proof. eapply transitive;[apply input|exact HR]. Defined.
Definition compose G r x k : derives G (Eq (load r (Mul x (Exp r)) k) (load r x (Succ k))).
Proof.
 unfold load;eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.associative|].
 apply multiplication_right;eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|].
 apply symmetry;apply arithmetic,multiplication_successor.
Defined.
Definition update G r x y k h B
 (HY:derives G (Le y (Mul x (Exp r)))) (HK:derives G (Le (Succ h) k))
 (HR:derives G (reserve r x k B)) : derives G (reserve r y h B).
Proof.
 eapply transitive;[apply monotone;[exact HY|apply reflexive]|].
 eapply left_equality;[apply symmetry,compose|].
 eapply transitive;[apply monotone;[apply reflexive|exact HK]|exact HR].
Defined.
Definition edge G h k (HK:derives G (Le (ArithmeticReadbackRecursionFuel.spend h) k)) : derives G (Le (Succ h) k).
Proof.
 eapply transitive;[|exact HK].
 unfold ArithmeticReadbackRecursionFuel.spend,ArithmeticReadbackRecursionFuel.margin.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.right_monotone.
 change (derives G (Le (numeral 1) (numeral 16))).
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition doubling G x : derives G (Eq (Add x x) (Mul x (Exp (Succ Zero)))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticReadbackMassDegree.twice|].
 eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|].
 apply multiplication_right,symmetry;exact (ArithmeticNumeralExponent.power 1 G).
Defined.
Definition count_update G x k h B
 (HK:derives G (Le (Succ h) k)) (HR:derives G (reserve (Succ Zero) x k B)) :
 derives G (reserve (Succ Zero) (Add x x) h B).
Proof. eapply update;[eapply right_equality;[apply doubling|apply reflexive]|exact HK|exact HR]. Defined.
Definition product_count G x y a
 (HX:derives G (Le x (Exp a))) (HY:derives G (Le y (Exp a))) :
 derives G (Le (Mul x y) (Exp (Add a a))).
Proof.
 eapply right_equality;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply ArithmeticProductComparison.monotone;assumption.
Defined.
Definition successor_gain G a e : derives G (Le
 (Succ (ArithmeticReplacementCodeBudget.gain a e))
 (Mul (Succ e) (Exp (Succ a)))).
Proof.
 eapply transitive;[apply ArithmeticRawExponentBudget.successor_scaled,ArithmeticRawExponentBudget.successor_positive|].
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentialSlack.exponential_step.
Defined.
Definition code_update G r a e f k h B
 (HF:derives G (Le f (ArithmeticReplacementCodeBudget.gain a e)))
 (HA:derives G (Le (Succ a) r)) (HK:derives G (Le (Succ h) k))
 (HR:derives G (reserve r (Succ e) k B)) : derives G (reserve r (Succ f) h B).
Proof.
 eapply update;[|exact HK|exact HR].
 eapply transitive;[apply successor_monotone;exact HF|].
 eapply transitive;[apply successor_gain|].
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentLaws.monotone;exact HA.
Defined.
Definition replacement_rate h S:=Succ (Mul (ArithmeticReplacementCodeBudget.rate h) S).
Lemma replacement_rate_rename h S f : rename_term f (replacement_rate h S)=replacement_rate (rename_term f h) (rename_term f S).
Proof. reflexivity. Qed.
Lemma replacement_rate_subst h S f : subst_term f (replacement_rate h S)=replacement_rate (subst_term f h) (subst_term f S).
Proof. reflexivity. Qed.
Definition replacement_update G h S s e k j B
 (HS:derives G (Le s S)) (HK:derives G (Le (Succ j) k))
 (HR:derives G (reserve (replacement_rate h S) (Succ e) k B)) : derives G
 (reserve (replacement_rate h S) (Succ (ArithmeticReplacementCodeBudget.budget h e s)) j B).
Proof.
 eapply code_update;[apply reflexive|apply successor_monotone,ArithmeticMultiplicationOrder.right_monotone;exact HS|exact HK|exact HR].
Defined.
End ArithmeticReadbackRawReserve.
Print Assumptions ArithmeticReadbackRawReserve.update.
Print Assumptions ArithmeticReadbackRawReserve.count_update.
Print Assumptions ArithmeticReadbackRawReserve.replacement_update.
