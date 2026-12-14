(** Positive actual node counts leave one code step for constructor reassembly. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential.
Module ArithmeticStandardBranchReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Import ArithmeticStandardBranchPotential.ArithmeticStandardBranchPotential.
Definition reserve S a j h i r:=Le (Add (Succ (Succ h)) (potential S i r)) (potential S j a).
Definition positive_reserve G S j a h i r
 (HH:derives G (Le (Succ Zero) h)) (HJ:derives G (Le (Add h i) j))
 (HR:derives G (Le r S)) (HA:derives G (Le (Succ Zero) a)) : derives G (reserve S a j h i r).
Proof.
 pose proof (positive_charge G S j Zero h i r HH HJ HR) as HP.
 assert (BASE:derives G (Le (Add (Succ h) (potential S i r)) (Mul j (unit S)))).
 { eapply right_equality;[apply arithmetic,addition_zero|exact HP]. }
 eapply left_equality;[apply symmetry,left_successor|].
 eapply transitive;[apply successor_monotone;exact BASE|].
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 apply ArithmeticAdditionOrder.right_monotone;exact HA.
Defined.
Definition two_left G x : derives G (Eq (Add (Succ (Succ Zero)) x) (Succ (Succ x))).
Proof. eapply transitivity;[apply left_successor|apply successor,one_left]. Defined.
Definition zero_reserve G S j a i r (HJ:derives G (Le i j))
 (HR:derives G (Le (Succ (Succ r)) a)) : derives G (reserve S a j Zero i r).
Proof.
 eapply left_equality;[apply symmetry,two_left|].
 eapply left_equality;[apply successor;apply arithmetic,addition_successor|].
 apply zero_decrease;[exact HJ|exact HR].
Defined.
Definition charge G S a j h i r (HR:derives G (reserve S a j h i r)) :
 derives G (Le (Add (Succ h) (potential S i r)) (potential S j a)).
Proof. apply ArithmeticCallBounds.forget_successor.
 eapply left_equality;[apply left_successor|exact HR]. Defined.
Definition clock_reserve G S a j h i r q L
 (HQ:derives G (Le (Add q (potential S j a)) L))
 (HR:derives G (reserve S a j h i r)) :
 derives G (Le (Succ (Add (Succ (Add q h)) (potential S i r))) L).
Proof.
 pose proof (advance_clock G q (Succ h) (potential S j a) (potential S i r) L HQ HR) as HB.
 eapply left_equality;[|exact HB].
 eapply transitivity.
 - apply addition_left,successor;apply arithmetic,addition_successor.
 - apply left_successor.
Defined.
End ArithmeticStandardBranchReserve.
Print Assumptions ArithmeticStandardBranchReserve.positive_reserve.
Print Assumptions ArithmeticStandardBranchReserve.zero_reserve.
Print Assumptions ArithmeticStandardBranchReserve.clock_reserve.
