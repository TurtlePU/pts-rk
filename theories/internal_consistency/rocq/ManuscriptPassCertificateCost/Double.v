(** A pair consumes a constant number of doublings in its bit length.
    The inverse inequality recovers one level from either physical child. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDiscreteOrder ArithmeticProductComparison ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticExponentLaws
 ArithmeticPairSquaring ArithmeticPairDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticDigitBounds
 ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticSuccessorDeductions ArithmeticTreeCodes.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Import Physical.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square. Local Abbreviation steps:=Storage.steps.
Definition ceiling h:=Exp(Exp h).
Definition score d h:=Add d(Mul(numeral 8)h).
Lemma mono G d e(H:derives G(Le d e)):derives G(Le(ceiling d)(ceiling e)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticExponentLaws.monotone,H. Qed.
Lemma next G d:derives G(Eq(ceiling(Succ d))(sq(ceiling d))).
Proof. eapply transitivity;[apply exponential,arithmetic,exponent_successor|apply ArithmeticExponentLaws.sum]. Qed.
Lemma two G:derives G(Eq(ceiling Zero)(numeral 2)).
Proof. eapply transitivity;[apply exponential,arithmetic,exponent_zero|exact(ArithmeticNumeralExponent.power 1 G)]. Qed.
Lemma below_two G d:derives G(Le(numeral 2)(ceiling d)).
Proof. eapply left_equality;[apply two|apply mono,zero]. Qed.
Lemma sum G h x y (X:derives G(Le x(ceiling h)))(Y:derives G(Le y(ceiling h))):derives G(Le(Add x y)(ceiling(Succ h))).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact X|exact Y]|].
 eapply right_equality;[apply symmetry,next|].
 eapply left_equality with(s:=Mul(ceiling h)(numeral 2)).
 - eapply transitivity;[apply arithmetic,multiplication_successor|apply addition_left,ArithmeticMultiplicationLaws.one_right].
 - apply ArithmeticMultiplicationOrder.right_monotone,below_two.
Qed.
Lemma product G h x y (X:derives G(Le x(ceiling h)))(Y:derives G(Le y(ceiling h))):derives G(Le(Mul x y)(ceiling(Succ h))).
Proof. eapply right_equality;[apply symmetry,next|apply ArithmeticProductComparison.monotone;assumption]. Qed.
Lemma tiny G h:derives G(Le(numeral 32)(ceiling(steps 3 h))).
Proof. eapply transitive with(t:=ceiling(numeral 3)).
 - eapply right_equality with(t:=numeral 256);[apply symmetry;unfold ceiling;eapply transitivity;
   [apply exponential;exact(ArithmeticNumeralExponent.power 3 G)|exact(ArithmeticNumeralExponent.power 8 G)]|
   apply ArithmeticNumeralDeductions.order;lia].
 - apply mono;exact(Physical.steps_mono 3 G Zero h (zero _ _)).
Qed.
Lemma bump n G d:derives G(Le(ceiling d)(ceiling(steps n d))).
Proof. apply mono,Physical.steps_grow. Qed.
Lemma join G h x y (X:derives G(Le x(ceiling h)))(Y:derives G(Le y(ceiling h))):derives G(Le(pair_term x y)(ceiling(steps 7 h))).
Proof. pose(d:=steps 3 h);pose(a:=transitive _ _ _ _ X(bump 3 G h));pose(b:=transitive _ _ _ _ Y(bump 3 G h)).
 pose(s:=sum G d x y a b);pose(p:=product G(Succ d)_ _ s s).
 pose(c:=sum G(Succ(Succ d))_ _ (transitive _ _ _ _(tiny G h)(bump 2 G d))p).
 exact(sum G(Succ(Succ(Succ d)))_ _ c(transitive _ _ _ _ a(bump 3 G d))). Qed.
Lemma square_reflect G x t (H:derives G(Le(sq x)(sq t))):derives G(Le x t).
Proof. eapply or_elim;[apply ArithmeticDiscreteOrder.compare|apply here|]. apply false_elim.
 eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible with(t:=sq t)|].
 eapply transitive;[|apply under;exact H]. eapply transitive;[|apply ArithmeticProductComparison.square_gap,here].
 apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticAdditionCancellation.extend_right. Qed.
Lemma pair_child G h x y side (H:derives G(Le(pair_term x y)(ceiling(Succ h)))):
 derives G(Le(if side:bool then x else y)(ceiling h)).
Proof. apply square_reflect;eapply transitive;[|eapply right_equality;[apply next|exact H]].
 eapply transitive with(t:=sq(Add x y)).
 - apply ArithmeticPairSquaring.monotone;destruct side;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - unfold pair_term;eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma no_pair G x y(H:derives G(Le(pair_term x y)(ceiling Zero))):derives G Bot.
Proof. eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible with(t:=numeral 2)|].
 eapply right_equality;[apply two|]. eapply transitive;[|exact H]. eapply transitive;[|apply ArithmeticPairDeductions.tag_bound].
 change(derives G(Le(numeral 3)(numeral 32)));apply ArithmeticNumeralDeductions.order;lia. Qed.
Lemma source G d h:derives G(Le h(score d h)).
Proof. eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone. change(derives G(Le(numeral 1)(numeral 8)));apply ArithmeticNumeralDeductions.order;lia. Qed.
Lemma operand G d h:derives G(Le d(score d h)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma append n G t:derives G(Eq(Add t(numeral n))(steps n t)).
Proof. induction n;[apply arithmetic,addition_zero|];eapply transitivity;[apply arithmetic,addition_successor|apply successor,IHn]. Qed.
Lemma step G d h:derives G(Eq(score d(Succ h))(steps 7(score(Succ d)h))).
Proof. unfold score;eapply transitivity;[apply addition_right,arithmetic,multiplication_successor|].
 eapply transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[exact(append 8 G(Add d(Mul(numeral 8)h)))|].
 do 7 apply successor;apply symmetry,ArithmeticSuccessorDeductions.left_successor. Qed.
Print Assumptions join.
Print Assumptions pair_child.
