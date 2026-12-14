(** A firing carries the row index and value which actually pay for its
    remaining joint-substitution histories. Both witnesses are bounded
    by the maximum of the same physical tower. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticSourceBinderLayout ArithmeticAdditionCancellation ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticTowerSyntax
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticGuardedJointCapture ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedJointCursor.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Local Abbreviation funds:=ArithmeticGuardedJointCapture.funds. Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Definition cursor h M B T n k b a:=exists_block 2 M (funds (up 2 h)(up 2 M)(up 2 B)(up 2 T)(Var 1)(Var 0)(up 2 n)(up 2 k)(up 2 b)(up 2 a)).
Lemma funds_sub h M B T j w n k b a f:subst_formula f (funds h M B T j w n k b a)=
 funds (subst_term f h)(subst_term f M)(subst_term f B)(subst_term f T)(subst_term f j)(subst_term f w)(subst_term f n)(subst_term f k)(subst_term f b)(subst_term f a).
Proof. unfold funds,last;cbn [subst_formula subst_term];rewrite ArithmeticTowerRowSyntax.segment_subst,ArithmeticTowerFixedIteration.advance_subst,ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity. Qed.
Lemma cursor_ren h M B T n k b a f:rename_formula f (cursor h M B T n k b a)=
 cursor (rn f h)(rn f M)(rn f B)(rn f T)(rn f n)(rn f k)(rn f b)(rn f a).
Proof. unfold cursor;rewrite ArithmeticBoundedClauseSyntax.block_rename,ArithmeticGuardedJointCapture.funds_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G h M B T j w n k b a (sg:derives G (seg h M B T))(room:derives G (Le (last (adv 155 j)k)h))(dw:derives G (digit T B j w))
 (bb:derives G (Le (Add n b)w))(ba:derives G (Le (Add n a)w)):derives G (cursor h M B T n k b a).
Proof.
 pose (idx:=transitive _ _ _ _ (ArithmeticSourceBinderLayout.increase G 0 155 j ltac:(lia))(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (adv 155 j) _) room)).
 pose (small:=and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg idx) dw)).
 pose (s:=fun i=>match i with 0=>w|_=>j end).
 unfold cursor;eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ s).
 - intros [|[|i]] z;[exact small|exact (transitive _ _ _ _ idx (and_left _ _ _ sg))|lia].
 - rewrite funds_sub,!ArithmeticLocalAssignments.assign_up;repeat first [exact sg|exact room|exact dw|exact bb|exact ba|apply and_intro].
Qed.
Definition open_cursor G h M B T n k b a X (C:derives G (cursor h M B T n k b a))
 (go:forall J f,mv G J f->forall j w,derives J (funds (rn f h)(rn f M)(rn f B)(rn f T)j w(rn f n)(rn f k)(rn f b)(rn f a))->derives J (rename_formula f X)):derives G X.
Proof. eapply eliminate;[|exact C];unfold ArithmeticQuantifierBlocks.raise;eapply (go _ _ (ArithmeticSourceModelWitnesses.under_block 2 G M _)(Var 1)(Var 0));apply here. Defined.
End ArithmeticGuardedJointCursor.
Print Assumptions ArithmeticGuardedJointCursor.pack.
