(** A finite branch budget for head work and structural descent.
    The node ceiling is fixed independently of this clock. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticAdditionAssociativity ArithmeticMultiplicationLaws
 ArithmeticMultiplicationOrder ArithmeticProductComparison ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticCallBounds.
Module ArithmeticStandardBranchPotential.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition unit S:=Succ (Succ S).
Definition potential S j a:=Add (Mul j (unit S)) a.
Lemma potential_rename S j a rho : rename_term rho (potential S j a)=potential (rename_term rho S) (rename_term rho j) (rename_term rho a).
Proof. reflexivity. Qed.
Lemma potential_subst S j a sigma : subst_term sigma (potential S j a)=potential (subst_term sigma S) (subst_term sigma j) (subst_term sigma a).
Proof. reflexivity. Qed.
Definition exchange G x y z : derives G (Eq (Add x (Add y z)) (Add y (Add x z))).
Proof. eapply transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition_left,ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionAssociativity.associative]. Defined.
Definition one_left G x : derives G (Eq (Add (Succ Zero) x) (Succ x)).
Proof. eapply transitivity;[apply left_successor|apply successor,ArithmeticAdditionOrder.left_zero]. Defined.
Definition head_charge G S h (HH:derives G (Le (Succ Zero) h)) :
 derives G (Le (Add (Succ h) S) (Mul h (unit S))).
Proof.
 eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 eapply left_equality.
 - eapply transitivity;[apply left_successor|].
   eapply transitivity;[apply successor,ArithmeticAdditionOrder.commutative|apply symmetry,left_successor].
 - apply ArithmeticAdditionOrder.monotone;[apply ArithmeticDigitBounds.product_lower;exact HH|apply reflexive].
Defined.
Definition positive_charge G S j a h i s
 (HH:derives G (Le (Succ Zero) h)) (HJ:derives G (Le (Add h i) j)) (HS:derives G (Le s S)) :
 derives G (Le (Add (Succ h) (potential S i s)) (potential S j a)).
Proof.
 eapply left_equality;[apply exchange|].
 eapply transitive with (t:=Add (Mul i (unit S)) (Mul h (unit S))).
 - apply ArithmeticAdditionOrder.right_monotone;eapply transitive;
   [apply ArithmeticAdditionOrder.right_monotone;exact HS|apply head_charge;exact HH].
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_left|].
   apply ArithmeticProductComparison.left_monotone.
   eapply left_equality;[apply ArithmeticAdditionOrder.commutative|exact HJ].
Defined.
Definition zero_decrease G S j a i s (HJ:derives G (Le i j)) (HS:derives G (Le (Succ s) a)) :
 derives G (Le (Succ (potential S i s)) (potential S j a)).
Proof.
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.monotone;[apply ArithmeticProductComparison.left_monotone;exact HJ|exact HS].
Defined.
Definition zero_charge G S j a i s (HJ:derives G (Le i j)) (HS:derives G (Le (Succ s) a)) :
 derives G (Le (Add (Succ Zero) (potential S i s)) (potential S j a)).
Proof. eapply left_equality;[apply symmetry,one_left|apply zero_decrease;[exact HJ|exact HS]]. Defined.
Definition clock_association G q h d : derives G
 (Eq (Add (Succ (Add q h)) d) (Add q (Add (Succ h) d))).
Proof. eapply transitivity;[apply addition_left,symmetry;apply arithmetic,addition_successor|apply ArithmeticAdditionAssociativity.associative]. Defined.
Definition advance_clock G q h parent child L
 (HQ:derives G (Le (Add q parent) L))
 (HC:derives G (Le (Add (Succ h) child) parent)) :
 derives G (Le (Add (Succ (Add q h)) child) L).
Proof.
 eapply left_equality;[apply symmetry,clock_association|].
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone;exact HC|exact HQ].
Defined.
Definition clock_bound G q h parent child L
 (HQ:derives G (Le (Add q parent) L))
 (HC:derives G (Le (Add (Succ h) child) parent)) : derives G (Le (Succ (Add q h)) L).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply advance_clock;[exact HQ|exact HC]]. Defined.
Definition structural_paid G h parent child (HC:derives G (Le (Add (Succ h) child) parent)) :
 derives G (Le (Succ child) parent).
Proof.
 eapply left_equality;[apply one_left|].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,successor_monotone,zero|exact HC].
Defined.
Definition binder_paid G n h parent child
 (HC:derives G (Le (Add (Succ h) child) parent)) : derives G (Le (Add (Succ n) child) (Add n parent)).
Proof.
 eapply left_equality.
 - eapply transitivity;[apply arithmetic,addition_successor|apply symmetry,left_successor].
 - apply ArithmeticAdditionOrder.right_monotone;eapply structural_paid;exact HC.
Defined.
Definition child_headroom G n h parent child K
 (HN:derives G (Le (Add n parent) K))
 (HC:derives G (Le (Add (Succ h) child) parent)) : derives G (Le (Add (Succ n) child) K).
Proof. eapply transitive;[eapply binder_paid;exact HC|exact HN]. Defined.
End ArithmeticStandardBranchPotential.
Print Assumptions ArithmeticStandardBranchPotential.positive_charge.
Print Assumptions ArithmeticStandardBranchPotential.zero_charge.
Print Assumptions ArithmeticStandardBranchPotential.advance_clock.
Print Assumptions ArithmeticStandardBranchPotential.child_headroom.
