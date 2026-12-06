(** Dyadic multiples of the two inherited child heights.  A finite sum
    or a constant multiple consumes only a fixed part of the parent key. *)
From Stdlib Require Import List Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticMultiplicationLaws
 ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticNumeralDeductions
 ArithmeticNumeralExponent ArithmeticExponentLaws.
From ManuscriptPassCertificateCost Require Double Composition Hit.
From ManuscriptApplicationMargin Require Margin Allowance.
From ManuscriptArithmeticDecoration Require Storage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation one := (Succ Zero).
Definition pool base p q := Add (Add (Composition.weight base p) (Composition.weight base q)) one.
Definition scale i x := Mul (Exp (numeral i)) x.
Lemma unit G B p q : le G one (pool B p q).
Proof. apply ArithmeticDigitBounds.extend_left. Qed.
Lemma operator G B p q : le G (Composition.weight B p) (pool B p q).
Proof. eapply transitive; apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma operand G B p q : le G (Composition.weight B q) (pool B p q).
Proof. eapply transitive; [apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. Qed.
Lemma start G x : le G x (scale 0 x).
Proof. unfold scale; eapply right_equality; [|apply reflexive].
 apply symmetry. eapply transitivity; [apply multiplication_left, arithmetic, exponent_zero|].
 eapply transitivity; [apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]. Qed.
Lemma grow G i j x (h:i<=j) : le G (scale i x) (scale j x).
Proof. apply ArithmeticProductComparison.left_monotone,ArithmeticExponentLaws.monotone,
 ArithmeticNumeralDeductions.order,h. Qed.
Lemma add G i x a b (l:le G a (scale i x)) (r:le G b (scale i x)) :
 le G (Add a b) (scale (S i) x).
Proof.
 eapply transitive; [apply ArithmeticAdditionOrder.monotone; [exact l|exact r]|].
 unfold scale; eapply right_equality; [|apply reflexive].
 apply symmetry. eapply transitivity; [apply multiplication_left, arithmetic, exponent_successor|].
 apply ArithmeticMultiplicationLaws.distribute_left.
Qed.
Lemma constant G k i x (small:k<=2^i) (pos:le G one x) : le G (numeral k) (scale i x).
Proof.
 eapply transitive with (t:=Exp(numeral i)).
 - eapply right_equality; [apply symmetry, ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order,small].
 - eapply left_equality; [apply ArithmeticMultiplicationLaws.one_right|].
   apply ArithmeticMultiplicationOrder.right_monotone,pos.
Qed.
Lemma times G k i j x a (small:k<=2^i) (old:le G a (scale j x)) :
 le G (Mul (numeral k) a) (scale (i+j) x).
Proof.
 eapply transitive with(t:=Mul (Exp(numeral i)) (scale j x)).
 - apply ArithmeticProductComparison.monotone; [|exact old].
   eapply right_equality; [apply symmetry,ArithmeticNumeralExponent.power|apply ArithmeticNumeralDeductions.order,small].
 - eapply right_equality; [|apply reflexive]. unfold scale. apply symmetry.
   eapply transitivity; [apply multiplication_left,exponential,symmetry,ArithmeticNumeralDeductions.add|].
   eapply transitivity; [apply multiplication_left,ArithmeticExponentLaws.sum|apply ArithmeticMultiplicationLaws.associative].
Qed.
Lemma steps G k i x a (small:k<=2^i) (pos:le G one x) (old:le G a (scale i x)) :
 le G (Storage.steps k a) (scale (S i) x).
Proof. eapply left_equality; [apply Double.append|]. apply add; [exact old|apply constant;assumption]. Qed.
Theorem parent G i B a g A T f u p q (small:i<=512):
 le G (scale i (pool B p q)) (Composition.weight B (Hit.whole a g A T f u p q)).
Proof.
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right with(t:=Zero)|].
 exact (Margin.uniform G B a g A T f u p q (Exp(numeral i)) Zero
   (Allowance.power_fits _ _ small) (zero _ _)).
Qed.
Print Assumptions parent.
