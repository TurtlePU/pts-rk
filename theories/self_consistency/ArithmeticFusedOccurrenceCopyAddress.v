(** Prefix addresses for constructor occurrences fit below the original
    raw code. The two child intervals are disjoint and do not require
    encoding or bounding a separate sequence of directions. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticPairDeductions ArithmeticSerializationBounds ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticBinaryConstructors.
Module ArithmeticFusedOccurrenceCopyAddress.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Definition first a:=Add a(Succ Zero).
Definition second a t:=Add a(Succ t).
Definition endpoint a t:=Add a t.
Definition span R a t:=Le(endpoint a t)R.
Theorem sizes G tag a b:derives G(Le(Succ(Add a b))(binary tag a b)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticSerializationBounds.pair_sum|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Definition start G R:derives G(span R Zero R).
Proof. eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive]. Defined.
Definition adjoining G a t:derives G(Eq(endpoint(first a)t)(second a t)).
Proof. eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|apply addition_right;eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply successor,ArithmeticAdditionOrder.left_zero]]. Defined.
Theorem children G R a tag t u(H:derives G(span R a(binary tag t u))):
 derives G(And(span R(first a)t)(span R(second a t)u)).
Proof.
 apply and_intro.
 - eapply left_equality;[apply symmetry,adjoining|eapply transitive;[|exact H];apply ArithmeticAdditionOrder.right_monotone;apply ArithmeticBinaryConstructors.first_bound].
 - assert (e:derives G(Eq(endpoint(second a t)u)(Add a(Succ(Add t u)))))by(eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|apply addition_right,ArithmeticSuccessorDeductions.left_successor]).
   eapply left_equality;[apply symmetry;exact e|eapply transitive;[|exact H];apply ArithmeticAdditionOrder.right_monotone,sizes].
Qed.
Definition contained G R a t(H:derives G(span R a t)):derives G(Le a R).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact H]. Defined.
Theorem disjoint G a t x z (left:derives G(Le(Succ x)(endpoint(first a)t)))(right:derives G(Le(second a t)z)):derives G(Le(Succ x)z).
Proof. eapply transitive;[eapply right_equality;[apply adjoining|exact left]|exact right]. Qed.
End ArithmeticFusedOccurrenceCopyAddress.
Print Assumptions ArithmeticFusedOccurrenceCopyAddress.children.
Print Assumptions ArithmeticFusedOccurrenceCopyAddress.disjoint.
