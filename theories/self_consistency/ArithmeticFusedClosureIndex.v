(** Source arity and elapsed target shifts share one envelope index. A
    shift and an atomic append each spend one unit; their sum is paid by
    the original visible width, independently of all later model codes. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticFusedFutureMapChoice ArithmeticFusedZeroSelection ArithmeticFusedClosureBudget.
Module ArithmeticFusedClosureIndex.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition index k age:=Add k age.
Definition live q k tick:=Le q (index k tick).
Lemma live_ren q k tick f:rename_formula f (live q k tick)=live (rename_term f q) (rename_term f k) (rename_term f tick).
Proof. reflexivity. Qed.
Lemma live_sub q k tick f:subst_formula f (live q k tick)=live (subst_term f q) (subst_term f k) (subst_term f tick).
Proof. reflexivity. Qed.
Lemma live_bounded q k tick:bounded (live q k tick).
Proof. constructor. Qed.
Definition room G w h k age (BK:derives G (Le k w)) (BA:derives G (Le age h)):
 derives G (Le (index k age) (ArithmeticFusedFutureMapChoice.visible w h)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact BK|exact BA]|].
 unfold ArithmeticFusedFutureMapChoice.visible;ArithmeticFusedZeroSelection.pick. Defined.
Definition initial G k:derives G (Eq (index k Zero) k).
Proof. apply arithmetic,addition_zero. Defined.
Definition append G k age:derives G (Eq (index (Succ k) age) (Succ (index k age))).
Proof. apply ArithmeticSuccessorDeductions.left_successor. Defined.
Definition shift G k age:derives G (Eq (index k (Succ age)) (Succ (index k age))).
Proof. apply arithmetic,addition_successor. Defined.
Definition live_initial G k tick:derives G (live k k tick).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition live_append G q k tick (H:derives G (live q k tick)):derives G (live (Succ q) (Succ k) tick).
Proof. eapply right_equality;[apply symmetry;apply append|apply ArithmeticSuccessorDeductions.successor_monotone;exact H]. Defined.
Definition live_shift G q k tick (H:derives G (live q k tick)):derives G (live (Succ q) k (Succ tick)).
Proof. eapply right_equality;[apply symmetry;apply shift|apply ArithmeticSuccessorDeductions.successor_monotone;exact H]. Defined.
Definition live_room G w h q k tick (H:derives G (live q k tick))
 (BK:derives G (Le k w)) (BT:derives G (Le tick h)):
 derives G (Le q (ArithmeticFusedFutureMapChoice.visible w h)).
Proof. exact (transitive G _ _ _ H (room G w h k tick BK BT)). Defined.
Definition live_append_room G w h q k tick (H:derives G (live q k tick))
 (BK:derives G (Le (Succ k) w)) (BT:derives G (Le tick h)):
 derives G (Le (Succ q) (ArithmeticFusedFutureMapChoice.visible w h)).
Proof. exact (live_room G w h (Succ q) (Succ k) tick (live_append G q k tick H) BK BT). Defined.
Definition live_shift_room G w h q k tick (H:derives G (live q k tick))
 (BK:derives G (Le k w)) (BT:derives G (Le (Succ tick) h)):
 derives G (Le (Succ q) (ArithmeticFusedFutureMapChoice.visible w h)).
Proof. exact (live_room G w h (Succ q) k (Succ tick) (live_shift G q k tick H) BK BT). Defined.
Definition stored_initial G V k E (HE:derives G (ArithmeticFusedClosureBudget.stored V k E)):
 derives G (ArithmeticFusedClosureBudget.stored V (index k Zero) E).
Proof. unfold index;eapply ArithmeticOrderDeductions.right_equality;[|exact HE].
 apply exponential,exponential,multiplication_right,successor,addition_right,symmetry,arithmetic,addition_zero.
Defined.
End ArithmeticFusedClosureIndex.
Print Assumptions ArithmeticFusedClosureIndex.room.
Print Assumptions ArithmeticFusedClosureIndex.live_append_room.
Print Assumptions ArithmeticFusedClosureIndex.live_shift_room.
