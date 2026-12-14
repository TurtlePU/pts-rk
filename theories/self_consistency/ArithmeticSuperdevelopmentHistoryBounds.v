(** Every stored term of a funded greedy history is scoped and fits the
    same data bound, including when the reverse index is the only index given. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticOrderDifference ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticDomainSyntax ArithmeticDigitBounds ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticParallelRoundResources ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelReadbackBudgets.
Module ArithmeticSuperdevelopmentHistoryBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Local Abbreviation segment:=ArithmeticTowerSyntax.segment.
Local Abbreviation history:=ArithmeticNormalHistorySyntax.history.
Theorem any_digit G p q h M b T n x y l L j w k z s c
 (R:derives G (ready M p)) (N:derives G (frame q)) (S:derives G (segment h M b T))
 (F:derives G (Le (last j l) s)) (B:derives G (Le s h)) (H:derives G (history (q 0) (q 5) n x y l L))
 (J:derives G (digitF T b j w)) (D:derives G (digitF T b s c)) (X:derives G (Le (Add n x) w)) (U:derives G (scope M p n x))
 (I:derives G (Le k l)) (Z:derives G (digitF L (Succ (q 0)) k z)):derives G (And (Le (Add n z) c) (scope M p n z)).
Proof.
 pose proof (ArithmeticOrderDifference.total G k l I) as diff.
 eapply ex_elim;[exact diff|];unfold shift_formula;cbn [rename_formula];rewrite ArithmeticParallelPassData.scope_rename.
 match goal with |-derives (?A::?K) _=>pose proof (and_right _ _ _ (here K A)) as e end.
 eapply (ArithmeticTypedSourceParallelReadbackBudgets.later _ (ArithmeticParallelPassBounds.acted Datatypes.S p) (ArithmeticParallelPassObservation.ren Datatypes.S q) (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (shift_term x) (shift_term y) (shift_term l) (shift_term L) (shift_term j) (shift_term w) (shift_term k) (Var 0) (shift_term z) (shift_term s) (shift_term c)).
 - apply under;pose proof (renaming _ _ Datatypes.S R) as r;rewrite ArithmeticParallelPassBounds.ready_rename in r;exact r.
 - apply under;pose proof (renaming _ _ Datatypes.S N) as r;rewrite ArithmeticParallelPassObservation.frame_rename in r;exact r.
 - apply under;pose proof (renaming _ _ Datatypes.S S) as r;rewrite ArithmeticTowerRowSyntax.segment_rename in r;exact r.
 - eapply transitive;[|apply under;exact (renaming _ _ Datatypes.S F)].
   unfold last;apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply ArithmeticProductComparison.monotone;[apply reflexive|eapply and_left;apply here]].
 - apply under;exact (renaming _ _ Datatypes.S B).
 - apply under;pose proof (renaming _ _ Datatypes.S H) as r;rewrite ArithmeticNormalHistorySyntax.history_rename in r;exact r.
 - apply under;pose proof (renaming _ _ Datatypes.S J) as r;rewrite bounded_digit_rename in r;exact r.
 - apply under;pose proof (renaming _ _ Datatypes.S D) as r;rewrite bounded_digit_rename in r;exact r.
 - apply under;exact (renaming _ _ Datatypes.S X).
 - apply under;pose proof (renaming _ _ Datatypes.S U) as r;rewrite ArithmeticParallelPassData.scope_rename in r;exact r.
 - exact (symmetry _ _ _ e).
 - apply under;pose proof (renaming _ _ Datatypes.S Z) as r;rewrite bounded_digit_rename in r;exact r.
Qed.
End ArithmeticSuperdevelopmentHistoryBounds.
Print Assumptions ArithmeticSuperdevelopmentHistoryBounds.any_digit.
