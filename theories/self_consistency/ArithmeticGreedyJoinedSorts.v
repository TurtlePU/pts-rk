(** Classifier codes joined at any greedy intermediate determine the same
    sort whenever they are separately exposed as sorts. The four histories
    may have unrelated lengths and live in four independent tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership ArithmeticParallelHistorySortAgreement.
Module ArithmeticGreedyJoinedSorts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant.ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryMembership.ArithmeticParallelHistoryMembership.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation hist p n x y k L:=(ArithmeticNormalHistorySyntax.history (p 0) (p 5) n x y k L).
Definition contains G p q n x y a k l L K (P:derives G (frm p)) (Q:derives G (frm q)) (H:derives G (hist p n x y k L)) (S0:derives G (chain q n x a l K)):derives G (occurs K (q 0) l y).
Proof.
 eapply (suffix G (Config (p 0) (p 5) n L k y (Member K (q 0) l)) k x);[exact (ArithmeticParallelHistorySortAgreement.member_closure G p q n x a l K k L a P Q S0)|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|eapply ArithmeticNormalHistorySyntax.initial;exact H|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact H|].
 eapply put;[apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact S0].
Defined.
Theorem joined G p q s t n A B y a b k l r m L K U V (P:derives G (frm p)) (Q:derives G (frm q)) (S0:derives G (frm s)) (T:derives G (frm t)) (HA:derives G (hist p n A y k L)) (HB:derives G (hist q n B y l K)) (SA:derives G (chain s n A a r U)) (SB:derives G (chain t n B b m V)):derives G (Eq a b).
Proof. eapply (ArithmeticParallelHistorySortAgreement.intersect G s t n A B a b r m U V y);[exact S0|exact T|exact SA|exact SB|exact (contains G p s n A y a k r L U P S0 HA SA)|exact (contains G q t n B y b l m K V Q T HB SB)]. Qed.
Theorem numbers G p q s t n A B y a b k l r m L K U V N Z C R i j (P:derives G (frm p)) (Q:derives G (frm q)) (S0:derives G (frm s)) (T:derives G (frm t)) (HA:derives G (hist p n A y k L)) (HB:derives G (hist q n B y l K)) (SA:derives G (chain s n A a r U)) (SB:derives G (chain t n B b m V)) (M:derives G (model N Z (Succ N))) (O:derives G (model C R (Succ C))) (I:derives G (fact Z (Succ N) Natural [a;i])) (J:derives G (fact R (Succ C) Natural [b;j])):derives G (Eq i j).
Proof. eapply (ArithmeticParallelHistorySortAgreement.number G N Z C R a b i j);[exact M|exact O|exact (joined G p q s t n A B y a b k l r m L K U V P Q S0 T HA HB SA SB)|exact I|exact J]. Qed.
End ArithmeticGreedyJoinedSorts.
Print Assumptions ArithmeticGreedyJoinedSorts.numbers.
