(** The Scope address on the entering tape digit pays the two exponents
    in the raw code estimate, including the depth and the supported sorts. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticNumericEnvelopes ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticAdditionOrder
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticNumeralDeductions ArithmeticCheckerFacts
 ArithmeticTermNodesBounds ArithmeticRawExponentBudget ArithmeticExponentLaws.
From ManuscriptArithmeticPass Require RawViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation left := ArithmeticAdditionCancellation.extend_right.
Local Abbreviation right := ArithmeticDigitBounds.extend_left.
Definition Q t:=Exp(Exp t).
Lemma address G z R n t j (scope:derives G(RawViews.sc z R n t))(mass:derives G(Le j t)):
 derives G(Le(ArithmeticNumericEnvelopes.ambient(Add(Add n t)j))z).
Proof.
 pose(u:=pair_term t Zero);pose(r:=Add n u).
 assert(pad:derives G(Le(Succ(Add n t))r)).
 { eapply left_equality;[apply arithmetic,addition_successor|].
   apply ArithmeticAdditionOrder.right_monotone,ArithmeticPairDeductions.left_bound. }
 pose(lim:=transitive _ _ _ _ mass(transitive _ _ _ _ (left G t Zero)
   (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticTermNodesBounds.pair_sum G t Zero))(right G n u)))).
 assert(big:derives G(Le(numeral 32)r)) by (eapply transitive;[apply ArithmeticPairDeductions.tag_bound|apply right]).
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _(and_left _ _ _ scope))].
 eapply transitive with(t:=Mul(numeral 16)(Add r r)).
 - apply ArithmeticProductComparison.monotone;[apply reflexive|].
   eapply left_equality;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticAdditionOrder.monotone;assumption].
 - eapply transitive with(t:=Mul r r).
   + eapply left_equality with(s:=Mul(numeral 32)r).
     * eapply transitivity;[apply multiplication_left,symmetry;exact(ArithmeticNumeralDeductions.add 16 16 G)|].
       eapply transitivity;[apply ArithmeticMultiplicationLaws.distribute_left|apply symmetry,ArithmeticMultiplicationLaws.distribute_right].
     * apply ArithmeticProductComparison.left_monotone,big.
   + eapply transitive with(t:=pair_term n u);[eapply transitive;[apply right|apply left]|].
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Lemma priced G z R n t j (scope:derives G(RawViews.sc z R n t))(mass:derives G(Le j t)):
 derives G(Le(Exp(ArithmeticRawExponentBudget.exponent(Add n t)Zero j))(Q z)).
Proof.
 apply ArithmeticExponentLaws.monotone.
 eapply left_equality;[apply symmetry;eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticExponentLaws.monotone;exact(address _ _ _ _ _ _ scope mass).
Qed.
