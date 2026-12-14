(** At elapsed round d, the two ordinary operands cost 26d tower rows.
    Charge a fixed 155 rows for substitution and addition, then reserve
    exactly the 26i rows for the remaining passes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionAssociativity ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticAdditionCancellation ArithmeticDiscreteOrder ArithmeticDigitBounds
 ArithmeticOrderDifference ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticParallelRoundResources ArithmeticTypedSourceSuperStripBudget ArithmeticSourceBinderLayout.
Module ArithmeticGuardedJointHistoryBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Definition split G j d i r (eq:derives G (Eq (Add i d) r)):derives G (Eq (last (last j d) i)(last j r)).
Proof.
 unfold last;eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|];apply addition_right.
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|];apply multiplication_right.
 eapply transitivity;[apply ArithmeticAdditionOrder.commutative|exact eq].
Qed.
Theorem remaining G j d i r h (eq:derives G (Eq (Add i d) r))(room:derives G (Le (last (adv 155 j)r) h)):
 derives G (Le (last (adv 155 (last j d))i) h).
Proof.
 eapply left_equality;[apply symmetry|exact room].
 eapply transitivity;[apply addition_left,ArithmeticTypedSourceSuperStripBudget.commute|];apply split;exact eq.
Qed.
Definition before G j d i h (room:derives G (Le (last (adv 155 (last j d))i) h)):derives G (Le (last j d) h).
Proof. eapply transitive;[exact (ArithmeticSourceBinderLayout.increase G 0 155 (last j d) ltac:(lia))|].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room].
Qed.
Definition observe G h M B T j d X (sg:derives G (seg h M B T))(idx:derives G (Le (last j d) h))
 (go:forall J f,mv G J f->forall w,derives J (digit (rn f T)(rn f B)(last (rn f j)(rn f d))w)->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticTowerRowSyntax.node_digits _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg idx))|].
 unfold shift_formula;eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));eapply and_right;apply here.
Defined.
Definition elapsed G i r X (idx:derives G (Le i r))
 (go:forall J f,mv G J f->forall d,derives J (Eq (Add (rn f i)d)(rn f r))->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOrderDifference.total _ _ _ idx)|];unfold shift_formula.
 eapply (go _ S (ArithmeticSourceModelWitnesses.under_binder _ _) (Var 0));apply symmetry;eapply and_right;apply here.
Defined.
End ArithmeticGuardedJointHistoryBudget.
Print Assumptions ArithmeticGuardedJointHistoryBudget.remaining.
