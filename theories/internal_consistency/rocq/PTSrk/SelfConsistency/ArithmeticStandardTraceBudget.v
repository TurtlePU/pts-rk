(** A linear certificate-budget index for counted structural readback.
    The literal target code pays for both children and each leading expansion. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticPairDeductions
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticBinaryConstructors.
Module ArithmeticStandardTraceBudget.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticAdditionOrder.ArithmeticAdditionOrder
 ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition budget j u:=Mul (Succ j) u.
Lemma budget_rename j u f : rename_term f (budget j u)=budget (rename_term f j) (rename_term f u).
Proof. reflexivity. Qed.
Lemma budget_subst j u f : subst_term f (budget j u)=budget (subst_term f j) (subst_term f u).
Proof. reflexivity. Qed.
Definition target_cover G j u : derives G (Le u (budget j u)).
Proof. eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|apply extend_left]. Defined.
Definition monotone G i j u v (HI:derives G (Le i j)) (HU:derives G (Le u v)) : derives G (Le (budget i u) (budget j v)).
Proof. apply ArithmeticProductComparison.monotone;[apply successor_monotone;exact HI|exact HU]. Defined.
Definition pair_sum G x y : derives G (Le (Succ (Add x y)) (pair_term x y)).
Proof. unfold pair_term;eapply transitive;[|apply extend_right].
 eapply transitive;[|apply ArithmeticPairDeductions.tag_margin].
 apply successor_monotone,ArithmeticPairDeductions.square_lower. Defined.
Definition binary_sum G tag x y : derives G (Le (Succ (Add x y)) (binary tag x y)).
Proof. eapply transitive;[apply pair_sum|apply forget_successor,ArithmeticPairDeductions.right_bound]. Defined.
Definition node_room G tag j x y l (HL:derives G (Le l j)) :
 derives G (Le (Add (budget j (Add x y)) (Succ l)) (budget j (binary tag x y))).
Proof.
 eapply transitive with (t:=budget j (Succ (Add x y))).
 - eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
   apply ArithmeticAdditionOrder.right_monotone,successor_monotone,HL.
 - apply ArithmeticMultiplicationOrder.right_monotone,binary_sum.
Defined.
Definition rearrange G h q k : derives G (Eq (Add h (Succ (Add q k))) (Add q (Succ (Add h k)))).
Proof.
 eapply transitivity;[apply arithmetic,addition_successor|].
 eapply transitivity;[apply successor|apply symmetry;apply arithmetic,addition_successor].
 eapply transitivity;[apply symmetry,associative|].
 eapply transitivity;[apply addition_left,commutative|apply associative].
Defined.
Definition head_room G tag j h k x y (HK:derives G (Le (Add h k) j)) :
 derives G (Le (Add h (Succ (Add (budget j (Add x y)) k))) (budget j (binary tag x y))).
Proof. eapply left_equality;[apply symmetry,rearrange|apply node_room;exact HK]. Defined.
Definition binder_room G tag j h x y (HH:derives G (Le h j)) :
 derives G (Le (Add h (Succ (budget j (Add x y)))) (budget j (binary tag x y))).
Proof.
 eapply transitive;[|apply head_room with (k:=Zero)].
 - apply ArithmeticAdditionOrder.right_monotone,successor_monotone,extend_right.
 - eapply left_equality;[apply symmetry;apply arithmetic,addition_zero|exact HH].
Defined.
Definition first_count G h i j : derives G (Le i (Add h (Add i j))).
Proof. eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition second_count G h i j : derives G (Le j (Add h (Add i j))).
Proof. eapply transitive;apply extend_left. Defined.
Definition head_first_count G h i j : derives G (Le (Add h i) (Add h (Add i j))).
Proof. apply ArithmeticAdditionOrder.right_monotone,extend_right. Defined.
End ArithmeticStandardTraceBudget.
Print Assumptions ArithmeticStandardTraceBudget.node_room.
Print Assumptions ArithmeticStandardTraceBudget.head_room.
Print Assumptions ArithmeticStandardTraceBudget.binder_room.
