(** Actual EA bounds for the original environment encoding. Each extension
    absorbs a double-exponential successor; no semantic model is used. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticProductComparison ArithmeticExponentLaws ArithmeticNumeralExponent ArithmeticNumeralDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticCallBounds.
Module ArithmeticEnvironmentLengthBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition growth k:=Exp (Exp k).
Lemma growth_rename k f : rename_term f (growth k)=growth (rename_term f k).
Proof. reflexivity. Qed.
Lemma growth_subst k f : subst_term f (growth k)=growth (subst_term f k).
Proof. reflexivity. Qed.
Definition growth_zero G : derives G (Eq (growth Zero) (numeral 2)).
Proof.
 eapply ArithmeticEquality.transitivity;[apply exponential;apply arithmetic,exponent_zero|].
 exact (ArithmeticNumeralExponent.power 1 G).
Defined.
Definition growth_step G k : derives G (Eq (growth (Succ k)) (Mul (growth k) (growth k))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply exponential;apply arithmetic,exponent_successor|].
 apply ArithmeticExponentLaws.sum.
Defined.
Definition empty G : derives G (Le (growth Zero) (atom GEmpty)).
Proof. eapply left_equality;[apply symmetry,growth_zero|apply ArithmeticNumeralDeductions.order;cbn;lia]. Defined.
Definition square_field G x y : derives G (Le (Mul x x) (pair_term x y)).
Proof.
 unfold pair_term;eapply transitive;[apply ArithmeticProductComparison.monotone;apply extend_right|].
 eapply transitive;[apply extend_left|apply extend_right].
Defined.
Definition extension G k E a (HE:derives G (Le (growth k) E)) :
 derives G (Le (growth (Succ k)) (binary GExtend E a)).
Proof.
 eapply left_equality;[apply symmetry,growth_step|].
 eapply transitive;[apply ArithmeticProductComparison.monotone;exact HE|].
 eapply transitive;[apply square_field|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Definition exponential_strict G a : derives G (Le (Succ (Exp a)) (Exp (Succ a))).
Proof.
 eapply right_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticDigitBounds.positive.
Defined.
Definition exponent_reflects G a b (HE:derives G (Le (Exp a) (Exp b))) : derives G (Le a b).
Proof.
 eapply or_elim;[apply compare|apply here|].
 apply false_elim;eapply imp_elim;[apply successor_impossible|].
 eapply transitive;[apply exponential_strict|].
 eapply transitive;[apply ArithmeticExponentLaws.monotone;apply here|apply under;exact HE].
Defined.
Definition depth G k E e (HK:derives G (Le (growth k) E)) (HE:derives G (Le E (Exp e))) :
 derives G (Le (Exp k) e).
Proof. apply exponent_reflects;eapply transitive;[exact HK|exact HE]. Defined.
Definition prefix_depth G d k E e (HD:derives G (Le d k))
 (HK:derives G (Le (growth k) E)) (HE:derives G (Le E (Exp e))) : derives G (Le (Exp d) e).
Proof. eapply transitive;[apply ArithmeticExponentLaws.monotone;exact HD|exact (depth G k E e HK HE)]. Defined.
End ArithmeticEnvironmentLengthBounds.
Print Assumptions ArithmeticEnvironmentLengthBounds.extension.
Print Assumptions ArithmeticEnvironmentLengthBounds.exponent_reflects.
Print Assumptions ArithmeticEnvironmentLengthBounds.prefix_depth.
