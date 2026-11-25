(** Sort agreement for the seven concrete tables produced by the actual
    bounded-round construction. Sort interpretations may use two further
    independent original checker tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier ArithmeticOriginalModelExistence ArithmeticNaturalFunctionality ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep ArithmeticParallelHistoryMembership ArithmeticParallelHistorySortAgreement.
Module ArithmeticParallelRoundSortAgreement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Definition world M (p:nat->term) i:=match i with
 |0=>runs M|1=>p 1|2=>raw M|3=>p 3|4=>forms M|5=>p 4|6=>p 2|_=>Succ (scopes M) end.
Definition frame G M p (F:derives G (ready M p)):derives G (ArithmeticParallelPassObservation.frame (world M p)).
Proof. apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ F))|apply and_intro];
 [exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))|
 exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))))]. Defined.
Definition sort_trace h M b T n p x a k L:=
 ArithmeticParallelRoundSyntax.history (ArithmeticParallelRoundStep.setup h M b T n p) x (unary TSort a) k L.
Theorem codes G h M b T p g W c U q n x a d k l K L (F:derives G (ready M p)) (H:derives G (ready W q))
 (A:derives G (sort_trace h M b T n p x a k K)) (B:derives G (sort_trace g W c U n q x d l L)):derives G (Eq a d).
Proof. exact (ArithmeticParallelHistorySortAgreement.sorts G (world M p) (world W q) n x a d k l K L (frame G M p F) (frame G W q H) A B). Qed.
Theorem labels G h M b T p g W c U q n x a d k l K L V R Y S i j
 (F:derives G (ready M p)) (H:derives G (ready W q))
 (A:derives G (sort_trace h M b T n p x a k K)) (B:derives G (sort_trace g W c U n q x d l L))
 (O:derives G (model V R (Succ V))) (P:derives G (model Y S (Succ Y)))
 (D:derives G (fact R (Succ V) Natural [a;i])) (E:derives G (fact S (Succ Y) Natural [d;j])):derives G (Eq i j).
Proof. exact (ArithmeticParallelHistorySortAgreement.number G V R Y S a d i j O P (codes G h M b T p g W c U q n x a d k l K L F H A B) D E). Qed.
End ArithmeticParallelRoundSortAgreement.
Print Assumptions ArithmeticParallelRoundSortAgreement.codes.
Print Assumptions ArithmeticParallelRoundSortAgreement.labels.
