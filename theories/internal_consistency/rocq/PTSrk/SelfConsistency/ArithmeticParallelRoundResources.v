(** The last admissible round pays exactly 26 more tower rows. The next row is identified with its computed value inside EA. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitSubstitution ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration
 ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticParallelPassBounds ArithmeticScopeCarrier
 ArithmeticWorkerBodyParallelProgram ArithmeticCheckerProgram ArithmeticFiniteComprehension ArithmeticSourceModelWitnesses.
Module ArithmeticParallelRoundResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticTowerSyntax.ArithmeticTowerSyntax ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticParallelPassBounds.ArithmeticParallelPassBounds.
Local Notation stride:=(ArithmeticTreeCodes.numeral 26).
Definition last j r:=Add j (Mul stride r).
Definition split_room G j r:derives G (Eq (last j (Succ r)) (last (advance 26 j) r)).
Proof. unfold last;eapply ArithmeticEquality.transitivity;[apply addition_right,arithmetic,multiplication_successor|].
 eapply ArithmeticEquality.transitivity;[apply addition_right,ArithmeticAdditionOrder.commutative|].
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticAdditionAssociativity.associative|apply addition_left,symmetry,advance_add].
Defined.
Definition rows G r j:derives G (Le r (last j r)).
Proof. eapply transitive with (t:=Mul stride r);[apply ArithmeticDigitBounds.product_lower;exact (ArithmeticTreeDeductions.numeral_order 1 26 ltac:(lia) G)|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition global_bound G M:derives G (Le M (runs M)).
Proof. eapply transitive;[apply source_region|exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Context [region M;region M;region M] 0)]. Defined.
Definition jump k G h M b T j w (F:derives G (segment h M b T)) (L:derives G (Le (advance k j) h)) (D:derives G (digitF T b j w)):
 derives G (digitF T b (advance k j) (iterate k w)).
Proof.
 pose proof (renaming _ _ Datatypes.S F) as F1;rewrite segment_rename in F1.
 pose proof (renaming _ _ Datatypes.S L) as L1;cbn [rename_formula] in L1;rewrite advance_rename in L1.
 pose proof (renaming _ _ Datatypes.S D) as D1;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in D1.
 eapply ex_elim;[exact (node_digits _ _ _ _ _ (segment_node _ _ _ _ _ _ F L))|]. unfold shift_formula;
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,advance_rename,iterate_rename.
 match goal with |-derives ?K _=>assert (V:derives K (digitF (shift_term T) (shift_term b) (advance k (shift_term j)) (Var 0))) by
 (replace (advance k (shift_term j)) with (shift_term (advance k j)) by (unfold shift_term;apply advance_rename);eapply and_right;apply here) end.
 eapply ArithmeticFiniteComprehension.value_equality;[eapply repeated;[apply under;exact F1|apply under;exact L1|exact V|apply under;exact D1]|exact V].
Defined.
End ArithmeticParallelRoundResources.
Print Assumptions ArithmeticParallelRoundResources.jump.
