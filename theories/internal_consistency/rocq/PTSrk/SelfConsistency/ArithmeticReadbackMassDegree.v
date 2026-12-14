(** Elementary degree accounting for mass-based readback. Every inequality
    below is a deduction in EA, including the nested callback estimate. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
 ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison
 ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent.
Module ArithmeticReadbackMassDegree.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition degree w:=Exp (Mul (numeral 4) w).
Definition callback a b:=Succ (Add (degree a) (degree b)).
Lemma degree_rename w f : rename_term f (degree w)=degree (rename_term f w).
Proof. reflexivity. Qed.
Lemma degree_subst w f : subst_term f (degree w)=degree (subst_term f w).
Proof. reflexivity. Qed.
Lemma callback_rename a b f : rename_term f (callback a b)=callback (rename_term f a) (rename_term f b).
Proof. reflexivity. Qed.
Lemma callback_subst a b f : subst_term f (callback a b)=callback (subst_term f a) (subst_term f b).
Proof. reflexivity. Qed.
Definition positive G w : derives G (Le (Succ Zero) (degree w)).
Proof. apply ArithmeticDigitBounds.positive. Defined.
Definition monotone G w v (H:derives G (Le w v)) : derives G (Le (degree w) (degree v)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone;exact H. Defined.
Definition sum G a b : derives G (Eq (degree (Add a b)) (Mul (degree a) (degree b))).
Proof.
 unfold degree;eapply ArithmeticEquality.transitivity;
 [apply exponential,ArithmeticMultiplicationLaws.distribute_right|apply ArithmeticExponentLaws.sum].
Defined.
Definition step G w : derives G (Eq (degree (Succ w)) (Mul (numeral 16) (degree w))).
Proof.
 unfold degree;eapply ArithmeticEquality.transitivity;[apply exponential;apply arithmetic,multiplication_successor|].
 eapply ArithmeticEquality.transitivity;[apply ArithmeticExponentLaws.sum|].
 eapply ArithmeticEquality.transitivity;[apply multiplication_right;exact (ArithmeticNumeralExponent.power 4 G)|].
 apply ArithmeticMultiplicationLaws.commutative.
Defined.
Definition factor_right G a b (HB:derives G (Le (Succ Zero) b)) : derives G (Le a (Mul a b)).
Proof.
 eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticDigitBounds.product_lower;exact HB.
Defined.
Definition product_positive G a b (HA:derives G (Le (Succ Zero) a))
 (HB:derives G (Le (Succ Zero) b)) : derives G (Le (Succ Zero) (Mul a b)).
Proof. eapply transitive;[exact HA|apply factor_right;exact HB]. Defined.
Definition twice G t : derives G (Eq (Mul (numeral 2) t) (Add t t)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.successor_left|].
 apply addition_left;eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticMultiplicationLaws.one_right.
Defined.
Definition four G t : derives G (Eq (Mul (numeral 4) t) (Add (Add t t) (Add t t))).
Proof.
 eapply ArithmeticEquality.transitivity;
 [apply multiplication_left,symmetry;exact (ArithmeticNumeralDeductions.add 2 2 G)|].
 eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.distribute_left|].
 apply addition;apply twice.
Defined.
Definition sum_four G t : derives G (Eq (Add t (Add (Add t t) t)) (Mul (numeral 4) t)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticAdditionAssociativity.associative|].
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 apply symmetry,four.
Defined.
Definition callback_expand G a b c : derives G (Eq (Add a (Mul (Succ (Add a b)) c))
 (Add a (Add (Add (Mul a c) (Mul b c)) c))).
Proof.
 apply addition_right;eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.successor_left|].
 apply addition_left,ArithmeticMultiplicationLaws.distribute_left.
Defined.
Definition callback_polynomial G a b c
 (HA:derives G (Le (Succ Zero) a)) (HB:derives G (Le (Succ Zero) b))
 (HC:derives G (Le (Succ Zero) c)) : derives G
 (Le (Add a (Mul (Succ (Add a b)) c)) (Mul (numeral 4) (Mul (Mul a b) c))).
Proof.
 eapply left_equality;[apply symmetry,callback_expand|].
 eapply right_equality;[apply sum_four|].
 apply ArithmeticAdditionOrder.monotone.
 - eapply transitive;[apply factor_right;exact HB|apply factor_right;exact HC].
 - apply ArithmeticAdditionOrder.monotone.
   + apply ArithmeticAdditionOrder.monotone;apply ArithmeticProductComparison.left_monotone.
     * apply factor_right;exact HB.
     * apply ArithmeticDigitBounds.product_lower;exact HA.
   + apply ArithmeticDigitBounds.product_lower,product_positive;assumption.
Defined.
Definition application G a b c : derives G (Le
 (Add (degree a) (Mul (callback a b) (degree c))) (degree (Succ (Add (Add a b) c)))).
Proof.
 eapply transitive;[apply callback_polynomial;apply positive|].
 eapply right_equality.
 - apply symmetry;eapply ArithmeticEquality.transitivity;[apply step|].
   apply multiplication_right;eapply ArithmeticEquality.transitivity;[apply sum|].
   apply multiplication_left,sum.
 - apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition callback_positive G a b : derives G (Le (Succ Zero) (callback a b)).
Proof. apply successor_monotone,zero. Defined.
Definition callback_left G a b : derives G (Le (Succ (degree a)) (callback a b)).
Proof. apply successor_monotone,ArithmeticAdditionCancellation.extend_right. Defined.
Definition callback_right G a b : derives G (Le (Succ (degree b)) (callback a b)).
Proof.
 apply successor_monotone;eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition input_degree G w : derives G (Le (Succ (degree w)) (Add (degree w) (degree w))).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone,positive.
Defined.
End ArithmeticReadbackMassDegree.
