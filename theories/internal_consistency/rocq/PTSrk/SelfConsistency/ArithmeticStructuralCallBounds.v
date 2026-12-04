(** Recursive Scope calls fit under the literal parent call, including the
    successor context length beneath a binder. All inequalities are EA proofs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticProductComparison ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticCallBounds
  ArithmeticCheckerProgram ArithmeticBinaryConstructors.
Module ArithmeticStructuralCallBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition pair_monotone G x y u v (HX:derives G (Le x u)) (HY:derives G (Le y v)) :
  derives G (Le (pair_term x y) (pair_term u v)).
Proof. unfold pair_term;apply ArithmeticAdditionOrder.monotone;[|exact HX].
  apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;
    apply ArithmeticAdditionOrder.monotone;assumption. Defined.
Definition tail_strict G a b (H:derives G (Le (Succ a) b)) :
  derives G (Le (Succ (pair_term a Zero)) (pair_term b Zero)).
Proof. apply ArithmeticPairDeductions.ordered;eapply left_equality;[apply left_successor|].
  apply ArithmeticAdditionOrder.left_monotone,H. Defined.
Definition tail_double G a b (H:derives G (Le (Succ (Succ a)) b)) :
  derives G (Le (Succ (Succ (pair_term a Zero))) (pair_term b Zero)).
Proof. eapply transitive;[apply successor_monotone,tail_strict,reflexive|apply tail_strict,H]. Defined.
Definition call_mono G op n a b (H:derives G (Le a b)) :
  derives G (Le (invoke op [n;a]) (invoke op [n;b])).
Proof. apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[exact H|apply reflexive]]]. Defined.
Definition binder_call G op n a b (H:derives G (Le (Succ (Succ a)) b)) :
  derives G (Le (invoke op [Succ n;a]) (invoke op [n;b])).
Proof.
  apply pair_monotone;[apply reflexive|apply forget_successor,ArithmeticPairDeductions.ordered].
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    eapply ArithmeticEquality.transitivity;[apply successor,arithmetic,addition_successor|].
    apply successor,symmetry,left_successor.
  - apply ArithmeticAdditionOrder.right_monotone,tail_double,H.
Defined.
Definition first_double G tag a b : derives G (Le (Succ (Succ a)) (binary tag a b)).
Proof. eapply transitive;[apply successor_monotone,ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition second_double G tag a b : derives G (Le (Succ (Succ b)) (binary tag a b)).
Proof. eapply transitive;[apply successor_monotone,ArithmeticPairDeductions.right_bound|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition first_call G op q n a b : derives G (Le (invoke op [n;a]) (invoke op [n;binary (tag q) a b])).
Proof. apply call_mono,forget_successor,first_bound. Defined.
Definition second_call G op q n a b : derives G (Le (invoke op [next q n;b]) (invoke op [n;binary (tag q) a b])).
Proof. destruct q;[apply binder_call,second_double|apply binder_call,second_double|apply call_mono,forget_successor,second_bound]. Defined.
Definition next_bound G q op n t : derives G (Le (next q n) (invoke op [n;t])).
Proof. destruct q;first [exact (call_field G op [n;t] 0)|eapply transitive;
  [apply ArithmeticPairDeductions.left_bound|apply forget_successor,ArithmeticPairDeductions.right_bound]]. Defined.
End ArithmeticStructuralCallBounds.
Print Assumptions ArithmeticStructuralCallBounds.first_call.
Print Assumptions ArithmeticStructuralCallBounds.second_call.
Print Assumptions ArithmeticStructuralCallBounds.next_bound.
