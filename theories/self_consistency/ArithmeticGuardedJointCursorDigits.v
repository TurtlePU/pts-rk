(** Record a cursor for the same two operand digits selected by the original
    application-history analysis. Their shared elapsed time gives both
    input bounds at one tower digit and leaves all remaining rounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticParallelPassData ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticSourceBinderLayout ArithmeticAdditionCancellation
 ArithmeticProjectedRawInput ArithmeticTowerFixedIteration ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticParallelRoundResources ArithmeticTypedSourceParallelDigits
 ArithmeticGuardedJointHistoryBudget ArithmeticGuardedJointCursor.
Module ArithmeticGuardedJointCursorDigits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation cursor:=ArithmeticGuardedJointCursor.cursor.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Definition rows p q (s:nat->term):=And (frame p)(And (frame q)(And (seg (s 0)(s 1)(s 2)(s 3))
 (And (Le (last (adv 155 (s 4))(s 7))(s 0))(And (digit (s 3)(s 2)(s 4)(s 5))
 (And (Le (Add(s 6)(s 8))(s 5))(And (Le (Add(s 6)(s 11))(s 5))
 (And (hist (p 0)(p 5)(s 6)(s 8)(s 9)(s 7)(s 10))(And (hist (q 0)(q 5)(s 6)(s 11)(s 12)(s 7)(s 13))
 (And (Le (s 14)(s 7))(And (digit (s 10)(Succ(p 0))(s 14)(s 15))(digit (s 13)(Succ(q 0))(s 14)(s 16)))))))))))).
Lemma rows_ren p q s g:rename_formula g (rows p q s)=rows (ren g p)(ren g q)(ren g s).
Proof. unfold rows,last;cbn [rename_formula rename_term];rewrite !frame_rename,ArithmeticTowerRowSyntax.segment_rename,ArithmeticTowerFixedIteration.advance_rename,
 !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Definition result (s:nat->term):=cursor (s 0)(s 1)(s 2)(s 3)(s 6)(s 14)(s 15)(s 16).
Lemma result_ren s f:rename_formula f (result s)=result (ren f s).
Proof. unfold result;rewrite ArithmeticGuardedJointCursor.cursor_ren;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition at_value G p q s o d z (v:derives G (rows p q s))(r:derives G (ready (s 1)o))(f0:derives G (scope (s 1)o (s 6)(s 8)))(a0:derives G (scope (s 1)o (s 6)(s 11)))
 (eq:derives G (Eq (Add (s 14)d)(s 7)))(val:derives G (digit (s 3)(s 2)(last (s 4)d)z)):derives G (result s).
Proof.
 pose (paid:=ArithmeticGuardedJointHistoryBudget.remaining G (s 4)d(s 14)(s 7)(s 0)eq ltac:(field v)).
 pose (idx:=ArithmeticGuardedJointHistoryBudget.before G (s 4)d(s 14)(s 0)paid).
 eapply (ArithmeticGuardedJointCursor.pack G (s 0)(s 1)(s 2)(s 3)(last (s 4)d)z(s 6)(s 14)(s 15)(s 16));[field v|exact paid|exact val| |].
 - eapply and_left;eapply (ArithmeticTypedSourceParallelDigits.digit G o p (s 0)(s 1)(s 2)(s 3)(s 6)(s 8)(s 9)(s 7)(s 10)(s 4)(s 5)(s 14)d(s 15)z);
 first [exact r|exact idx|exact val|exact eq|exact f0|field v].
 - eapply and_left;eapply (ArithmeticTypedSourceParallelDigits.digit G o q (s 0)(s 1)(s 2)(s 3)(s 6)(s 11)(s 12)(s 7)(s 13)(s 4)(s 5)(s 14)d(s 16)z);
 first [exact r|exact idx|exact val|exact eq|exact a0|field v].
Qed.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition at_elapsed G p q s o d (v:derives G (rows p q s))(r:derives G (ready (s 1)o))(f0:derives G (scope (s 1)o (s 6)(s 8)))(a0:derives G (scope (s 1)o (s 6)(s 11)))
 (eq:derives G (Eq (Add (s 14)d)(s 7))):derives G (result s).
Proof.
 pose (paid:=ArithmeticGuardedJointHistoryBudget.remaining G (s 4)d(s 14)(s 7)(s 0)eq ltac:(field v)).
 eapply (ArithmeticGuardedJointHistoryBudget.observe G (s 0)(s 1)(s 2)(s 3)(s 4)d _ ltac:(field v) (ArithmeticGuardedJointHistoryBudget.before _ _ _ _ _ paid)).
 intros J g m z val;rewrite result_ren;eapply (at_value J (ren g p)(ren g q)(ren g s)(ren g o)(rn g d) z);
 [lift m v rows_ren|lift m r ArithmeticParallelPassBounds.ready_rename|lift m f0 ArithmeticParallelPassData.scope_rename|lift m a0 ArithmeticParallelPassData.scope_rename|exact (m _ eq)|exact val].
Qed.
Definition scoped G p q s o (v:derives G (rows p q s))(r:derives G (ready (s 1)o))(sf:sc G (s 6)(s 8))(sa:sc G (s 6)(s 11)):derives G (result s).
Proof.
 assert (idx:derives G (Le (s 4)(s 0))) by (eapply transitive;[exact (ArithmeticSourceBinderLayout.increase G 0 155 (s 4) ltac:(lia))|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field v]]).
 assert (small:derives G (Le (s 5)(s 1))) by (eapply and_left;eapply ArithmeticTowerRowSyntax.node_value;[eapply ArithmeticTowerRowSyntax.segment_node;[field v|exact idx]|field v]).
 destruct sf as [U [R [m1 b]]],sa as [V [S0 [m2 a]]].
 pose (f0:=ArithmeticParallelPassExistence.scoped G U R (s 1)o(s 6)(s 8)m1 r (transitive G (Add(s 6)(s 8))(s 5)(s 1) ltac:(field v) small) b).
 pose (a0:=ArithmeticParallelPassExistence.scoped G V S0 (s 1)o(s 6)(s 11)m2 r (transitive G (Add(s 6)(s 11))(s 5)(s 1) ltac:(field v) small) a).
 eapply (ArithmeticGuardedJointHistoryBudget.elapsed G (s 14)(s 7) _ ltac:(field v));intros J g m d eq;rewrite result_ren.
 eapply (at_elapsed J (ren g p)(ren g q)(ren g s)(ren g o)d);
 [lift m v rows_ren|lift m r ArithmeticParallelPassBounds.ready_rename|lift m f0 ArithmeticParallelPassData.scope_rename|lift m a0 ArithmeticParallelPassData.scope_rename|exact eq].
Qed.
Theorem select G p q s (v:derives G (rows p q s))(sf:sc G (s 6)(s 8))(sa:sc G (s 6)(s 11)):derives G (result s).
Proof. eapply (ArithmeticParallelPassModels.all_tables G (s 1));intros J g o m bounds r;rewrite result_ren.
 eapply (scoped J (ren g p)(ren g q)(ren g s)o);[lift m v rows_ren|exact r|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sf)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)].
Qed.
End ArithmeticGuardedJointCursorDigits.
Print Assumptions ArithmeticGuardedJointCursorDigits.select.
