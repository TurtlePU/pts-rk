(** Paired substitution commutes with the cap invariant. Under a binder
    the actual original Shift rows construct both caps for the lifted
    replacement in exactly the same receiver. *)
From Stdlib Require Import List.
From ManuscriptPositiveDescent Require Import Nodes OperationRows Operation CapRaw.
From ManuscriptDegreeDescent Require Import DegreeCaps.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Lemma shift_images:raised_images false.
Proof. intros G q V D W R0 k u v t h M I X Y;apply and_intro;[eapply left_equality;[exact X|exact(L _ _ _ I)]|
 eapply left_equality;[exact Y|exact(R _ _ _ I)]]. Qed.
Theorem shift G b V D W R0 k s h x j t y
 (M:derives G(ready V D W R0 k))(C:derives G(cap V D s h x k))(E:derives G(eligible b x k))
 (X:derives G(fact R0(Succ W)Shift[j;s;t]))(Y:derives G(fact R0(Succ W)Shift[j;h;y])):
 derives G(cap V D t y(limit b W k)k).
Proof. eapply(Operation.run _ false b shift_images _ _ _ _ _ _ _ _ j Zero Zero);
 [exact M|exact C|exact E|apply and_intro;apply zero|exact X|exact Y]. Qed.
Lemma sub_images:raised_images true.
Proof.
 intros G q V D W R0 k u v t h M I X Y;destruct q.
 1,2:apply and_intro;[eapply(shift _ true)|eapply(shift _ false)];
 [exact M|exact(L _ _ _ I)|apply reflexive|exact X|exact Y|exact M|exact(L _ _ _ I)|apply eq_reflexivity|exact X|exact Y].
 apply and_intro;[eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ X Y (eq_reflexivity _ _)(eq_reflexivity _ _) (L _ _ _ I))|
 eapply(Nodes.move _ _ _ _ _ _ _ _ _ _ _ X Y (eq_reflexivity _ _)(eq_reflexivity _ _) (R _ _ _ I))].
Qed.
Theorem substitute G b V D W R0 k s h x j u v t y
 (M:derives G(ready V D W R0 k))(C:derives G(cap V D s h x k))(E:derives G(eligible b x k))
 (U:derives G(images true V D W k u v))
 (X:derives G(fact R0(Succ W)Substitute[j;u;s;t]))(Y:derives G(fact R0(Succ W)Substitute[j;v;h;y])):
 derives G(cap V D t y(limit b W k)k).
Proof. exact(Operation.run G true b sub_images _ _ _ _ _ _ _ _ _ _ _ _ _ M C E U X Y). Qed.
Print Assumptions shift.
Print Assumptions substitute.
