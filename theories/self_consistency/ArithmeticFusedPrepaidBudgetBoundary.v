(** Saturating the unscaled source grade preserves the incoming lookup
    state and every strict resource premise independent of grade.  At
    saturation there is exactly one binder grade left for a strict child. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticOrderDifference
 ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws
 ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticFormulaActions
 ArithmeticTypingOffsetParameters ArithmeticFusedGradedLookup ArithmeticFusedPrepaidBudget.
Module ArithmeticFusedPrepaidBudgetBoundary.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation two:=(Succ one).

Definition saturated G B h j N (full:derives G (Eq B (Add h (Succ j)))) (two_rows:derives G (Le two N)):
 derives G (Not (Le (Add (Add h N) j) B)).
Proof.
 assert (at_two:derives G (Eq (Add (Add h two) j) (Succ B))).
 { eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.permute|].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
   apply ArithmeticEquality.successor.
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.successor,arithmetic,addition_zero|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticEquality.symmetry,arithmetic,addition_successor|].
   apply ArithmeticEquality.symmetry,full. }
 assert (over:derives G (Le (Succ B) (Add (Add h N) j))).
 { eapply left_equality;[exact at_two|apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.right_monotone,two_rows]. }
 apply imp_intro;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply transitive;[apply under;exact over|apply here].
Defined.

Definition at_capacity G B g j N Q seed n D X
 (grade:derives G (Le (Add g (Succ j)) B)) (two_rows:derives G (Le two N))
 (root:derives G (ArithmeticFusedGradedLookup.state Q seed g n D))
 (consume:forall J f, (forall Y,derives G Y->derives J (rename_formula f Y))->forall h,
  derives J (Le (rename_term f g) h)->
  derives J (Eq (rename_term f B) (Add h (Succ (rename_term f j))))->
  derives J (ArithmeticFusedGradedLookup.state (ArithmeticTypingOffsetParameters.rename_parameters f Q)
    (rename_term f seed) h (rename_term f n) (rename_term f D))->
  derives J (Not (Le (Add (Add h (rename_term f N)) (rename_term f j)) (rename_term f B)))->
  derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (renaming _ _ Datatypes.S root) as pr.
 rewrite ArithmeticFusedGradedLookup.state_ren in pr.
 pose proof (renaming _ _ Datatypes.S two_rows) as pt.
 eapply ex_elim;[exact (ArithmeticOrderDifference.total G _ _ grade)|].
 apply (consume _ Datatypes.S ltac:(intros Y p;apply under;exact (renaming _ _ _ p)) (Add (shift_term g) (Var 0))).
 - apply ArithmeticAdditionCancellation.extend_right.
 - eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|apply ArithmeticMultiplicationLaws.permute].
 - eapply ArithmeticFusedPrepaidBudget.promote_to;[apply ArithmeticAdditionCancellation.extend_right|apply under;exact pr].
 - eapply saturated;[|apply under;exact pt].
   eapply ArithmeticEquality.transitivity;[eapply and_right;apply here|apply ArithmeticMultiplicationLaws.permute].
Defined.
End ArithmeticFusedPrepaidBudgetBoundary.
Print Assumptions ArithmeticFusedPrepaidBudgetBoundary.at_capacity.
