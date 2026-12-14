(** Two binder intervals and their fixed constructions fit before a
    cubic beta-worker suffix at the original proof node. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticAdditionOrder
 ArithmeticDigitBounds ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticNumeralDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticTypedSourceApplicationReserve.
Module ArithmeticTypedSourceBetaReserve.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition remaining r d:=Mul (numeral 1024) (ArithmeticTypedSourceApplicationReserve.cube (Add r d)).
Theorem parent G j r d c (EQ:derives G (Eq (pair_term j (pair_term r d)) c)) (R:derives G (Le (numeral 4096) r)):
 derives G (Le (Add d (Add (Add d (numeral 2745)) (remaining r d))) c).
Proof.
 pose (x:=Add r d);pose proof (ArithmeticTypedSourceApplicationReserve.parent G j r d c EQ R) as CAP.
 assert (D:derives G (Le d x)) by apply ArithmeticDigitBounds.extend_left.
 assert (K:derives G (Le (numeral 2745) x)).
 { eapply transitive;[apply (ArithmeticNumeralDeductions.order 4096 2745);lia|];eapply transitive;[exact R|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (SM:derives G (Le (Add d (numeral 2745)) (remaining r d))).
 { eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact D|exact K]|].
   assert (TW:derives G (Eq (Add x x) (Mul (numeral 2) x))).
   { eapply transitivity;[|apply symmetry,ArithmeticMultiplicationLaws.successor_left].
     apply addition_left,symmetry;eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]. }
   eapply left_equality;[apply symmetry;exact TW|]. unfold remaining;fold x.
   apply ArithmeticProductComparison.monotone;[exact (ArithmeticNumeralDeductions.order 1024 2 ltac:(lia) G)|apply ArithmeticTypedSourceApplicationReserve.grows]. }
 eapply transitive;[|exact CAP];apply ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact SM|].
 unfold remaining,ArithmeticTypedSourceApplicationReserve.reserve;fold x.
 eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
 eapply right_equality;[apply multiplication_left;apply (ArithmeticNumeralDeductions.add 1024 1024)|apply reflexive].
Defined.
End ArithmeticTypedSourceBetaReserve.
Print Assumptions ArithmeticTypedSourceBetaReserve.parent.
