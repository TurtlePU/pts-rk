(** Binary numeral codes zero and one are exceptional for squaring the
    bare field. The physical singleton field list of CVar absorbs both. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticNaturalInjectivity ArithmeticTreeCodes ArithmeticNaturalSuccessorBound ArithmeticPositiveSuccessor ArithmeticPositiveChildCodes
 ArithmeticSuccessorCodeBounds ArithmeticPaddedPairBounds ArithmeticPairSquaring ArithmeticNaturalFunctionality
 ArithmeticCallCongruence ArithmeticAdditionOrder ArithmeticNumeralDeductions ArithmeticPositiveCases ArithmeticArgumentPruning.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sq:=ArithmeticPairSquaring.square.
Lemma padded G x y:derives G(Le(pair_term x y)(sq(Add(Add(numeral 32)(Add x y))x))).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticPaddedPairBounds.sum_squares].
 apply ArithmeticAdditionOrder.monotone;[|apply ArithmeticPairSquaring.lower].
 eapply transitive;[|apply ArithmeticPaddedPairBounds.sum_squares].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticPairSquaring.lower|apply reflexive].
Qed.
Local Ltac exceptional:=apply ArithmeticPairSquaring.unary_bound;
 cbn[codes];eapply transitive;[apply padded|apply ArithmeticPairSquaring.monotone];
 unfold ArithmeticSuccessorCodeBounds.two_code,ArithmeticSuccessorCodeBounds.one,
 ArithmeticPositiveCases.constructor,unary,atom,ArithmeticPositiveCases.tag,ArithmeticTreeCodes.tag_number,pair_term;ArithmeticSuccessorCodeBounds.literal_bound.
Lemma zero_case G:derives G(Le(node CVar[Succ Zero])(sq(node CVar[Zero]))).
Proof. exceptional. Qed.
Lemma one_case G:derives G(Le(node CVar[ArithmeticSuccessorCodeBounds.two_code])(sq(node CVar[Succ Zero]))).
Proof. exceptional. Qed.
Lemma equal_code G x y (E:derives G(Eq x y)):derives G(Eq(node CVar[x])(node CVar[y])).
Proof. unfold node,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[exact E|apply eq_reflexivity]]. Qed.
Lemma change_indices G a b x y (A:derives G(Eq a x))(B:derives G(Eq b y))(p:derives G(Le(node CVar[y])(sq(node CVar[x])))):
 derives G(Le(node CVar[b])(sq(node CVar[a]))).
Proof. eapply left_equality;[apply equal_code,symmetry,B|];eapply right_equality;[apply multiplication;apply equal_code,symmetry,A|exact p]. Qed.
Theorem successor G W R c i d (M:derives G(model W R(Succ W)))(C:derives G(fact R(Succ W)Natural[c;i]))
 (D:derives G(fact R(Succ W)Natural[d;Succ i])):derives G(Le(node CVar[d])(sq(node CVar[c]))).
Proof.
 pose(pos:=ArithmeticNaturalSuccessorBound.positive_successor _ _ _ _ _ M D).
 eapply or_elim;[exact(ArithmeticNaturalFunctionality.natural_view _ _ _ _ _ _ M C)| |].
 - eapply change_indices;[eapply and_left;apply here| |apply zero_case].
   eapply ArithmeticPositiveChildCodes.one_code;[apply under,M|].
   eapply two_equal;[apply eq_reflexivity|apply successor;eapply and_right;apply here|apply under,pos].
 - eapply or_elim;[apply(ArithmeticPositiveSuccessor.bound _ W R c i d);[apply under,M|apply here|apply under,pos]| |].
   + eapply change_indices;[eapply and_left;apply here|eapply and_right;apply here|apply one_case].
   + apply ArithmeticPairSquaring.unary_bound,ArithmeticPairSquaring.changed_tag;[apply here|apply ArithmeticPairSquaring.lower].
Qed.
Print Assumptions successor.
Theorem moved G W R k c i d j (M:derives G(model W R(Succ W)))
 (C:derives G(fact R(Succ W)Natural[c;i]))(D:derives G(fact R(Succ W)Natural[d;j]))
 (indices:derives G(ArithmeticIndexBump.bump k i j)):derives G(Le(node CVar[d])(sq(node CVar[c]))).
Proof.
 eapply or_elim;[exact indices| |].
 - eapply change_indices with(x:=c)(y:=c);[apply eq_reflexivity| |apply ArithmeticPairSquaring.lower].
   eapply(ArithmeticNaturalInjectivity.natural_injective _ W R d i c);[apply under,M| |apply under,C].
   eapply two_equal;[apply eq_reflexivity|eapply and_right;apply here|apply under,D].
 - eapply(successor _ W R c i d);[apply under,M|apply under,C|].
   eapply two_equal;[apply eq_reflexivity|eapply and_right;apply here|apply under,D].
Qed.
Print Assumptions moved.
