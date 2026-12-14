(** Supply every intermediate trace in the joint-history induction with a
    single physical tower and one pass graph. The fixed 155-row charge is
    paid once in the common budget for all splits of the sweep count. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax
 ArithmeticTermTowerBounds ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration ArithmeticParallelRoundResources ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceParallelDigits ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames
 ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistoryTrace ArithmeticGuardedJointHistoryBudget ArithmeticGuardedJointHistoryRaw
 ArithmeticGuardedJointHistories ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedJointHistoryFunding.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames
 ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistoryTrace.ArithmeticGuardedJointHistoryTrace.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation seg:=ArithmeticTowerSyntax.segment. Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Record window G p h M B T q j w:=Window {
 equipment:layout p M q; pass_ready:derives G (ready M q); tower:derives G (seg h M B T);
 raw_space:derives G (Le M (p 6)); end_room:derives G (Le (last (adv 155 j)(p 1)) h);
 start_digit:derives G (digit T B j w);
 body_size:derives G (Le (Add (Succ(p 0))(p 17))w); body_scope:derives G (scope M q (Succ(p 0))(p 17));
 arg_size:derives G (Le (Add(p 0)(p 18))w); arg_scope:derives G (scope M q (p 0)(p 18)) }.
Definition window_up G p h M B T q j w J f (m:mv G J f)(win:window G p h M B T q j w):
 window J (ren f p)(rn f h)(rn f M)(rn f B)(rn f T)(ren f q)(rn f j)(rn f w).
Proof.
 destruct win as [I r s big e dw bs sb asz sa];constructor;[exact (layout_up _ _ _ f I)| | |exact (m _ big)| | |exact (m _ bs)| |exact (m _ asz)|].
 - pose proof (m _ r) as H;rewrite ArithmeticParallelPassBounds.ready_rename in H;exact H.
 - pose proof (m _ s) as H;rewrite ArithmeticTowerRowSyntax.segment_rename in H;exact H.
 - pose proof (m _ e) as H;unfold last in H;cbn [rename_formula rename_term] in H;rewrite ArithmeticTowerFixedIteration.advance_rename in H;exact H.
 - pose proof (m _ dw) as H;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in H;exact H.
 - pose proof (m _ sb) as H;rewrite ArithmeticParallelPassData.scope_rename in H;exact H.
 - pose proof (m _ sa) as H;rewrite ArithmeticParallelPassData.scope_rename in H;exact H.
Defined.
Record tracks G p:=Tracks {
 observed_body:derives G (frame (observer Body p)); observed_arg:derives G (frame (observer Argument p));
 selected_body:derives G (body_history p); selected_arg:derives G (arg_history p);
 original_table:derives G (ArithmeticCheckerFacts.model (p 6)(p 7)(Succ(p 6))) }.
Definition tracks_up G p J f (m:mv G J f)(s:tracks G p):tracks J (ren f p).
Proof. destruct s as [b a u v r];constructor.
 - pose proof (m _ b) as H;rewrite frame_rename in H;exact H.
 - pose proof (m _ a) as H;rewrite frame_rename in H;exact H.
 - pose proof (m _ u) as H;unfold body_history in H;rewrite ArithmeticNormalHistorySyntax.history_rename in H;exact H.
 - pose proof (m _ v) as H;unfold arg_history in H;rewrite ArithmeticNormalHistorySyntax.history_rename in H;exact H.
 - pose proof (m _ r) as H;rewrite ArithmeticCheckerFacts.model_rename in H;exact H.
Defined.
Definition fixed_tracks G N p (v:fixed G N p):tracks G p:=
 Tracks _ _ (body_frame _ _ _ v)(arg_frame _ _ _ v)(body_rows _ _ _ v)(arg_rows _ _ _ v)(raw_model _ _ _ v).
Definition at_value G p h M B T q j w i d b a z (v:tracks G p)(win:window G p h M B T q j w)(id:derives G (Le i (p 1)))
 (db:derives G (body_digit p i b))(da:derives G (arg_digit p i a))(eq:derives G (Eq (Add i d)(p 1)))(dw:derives G (digit T B (last j d)z)):
 derives G (request p i b a).
Proof.
 destruct win as [I mr sg big room start bs sb asz sa].
 pose (paid:=ArithmeticGuardedJointHistoryBudget.remaining _ _ _ _ _ _ eq room).
 pose (here0:=ArithmeticGuardedJointHistoryBudget.before _ _ _ _ _ paid).
 pose (hb:=ArithmeticTypedSourceParallelDigits.digit G q (observer Body p) h M B T (Succ(p 0))(p 17)(p 15)(p 1)(p 3)j w i d b z
 mr (observed_body _ _ v) sg here0 (selected_body _ _ v) start dw bs sb eq db).
 pose (ha:=ArithmeticTypedSourceParallelDigits.digit G q (observer Argument p) h M B T (p 0)(p 18)(p 16)(p 1)(p 5)j w i d a z
 mr (observed_arg _ _ v) sg here0 (selected_arg _ _ v) start dw asz sa eq da).
 eapply (ArithmeticGuardedJointHistoryRaw.construct G p h M B T q (last j d) z i b a I mr sg (original_table _ _ v) big paid dw).
 unfold ArithmeticGuardedJointHistoryRaw.pair;repeat first [exact id|exact db|exact da|exact (and_left _ _ _ hb)|exact (and_right _ _ _ hb)|exact ha|apply and_intro].
Qed.
Local Ltac move_digit m h:=let z:=fresh in pose proof (m _ h) as z;unfold body_digit,arg_digit in z;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in z;exact z.
Definition at_elapsed G p h M B T q j w i d b a (v:tracks G p)(win:window G p h M B T q j w)(id:derives G (Le i (p 1)))
 (db:derives G (body_digit p i b))(da:derives G (arg_digit p i a))(eq:derives G (Eq (Add i d)(p 1))):derives G (request p i b a).
Proof.
 destruct win as [I mr sg big room start bs sb asz sa] eqn:fields.
 pose (paid:=ArithmeticGuardedJointHistoryBudget.remaining _ _ _ _ _ _ eq room).
 eapply (ArithmeticGuardedJointHistoryBudget.observe G h M B T j d _ sg (ArithmeticGuardedJointHistoryBudget.before _ _ _ _ _ paid)).
 intros J f m z dw;rewrite request_ren.
 eapply (at_value J (ren f p)(rn f h)(rn f M)(rn f B)(rn f T)(ren f q)(rn f j)(rn f w)(rn f i)(rn f d)(rn f b)(rn f a)z
 (tracks_up _ _ _ _ m v)(window_up _ _ _ _ _ _ _ _ _ _ _ m win) (m _ id));[move_digit m db|move_digit m da|exact (m _ eq)|exact dw].
Qed.
Definition at_index G p h M B T q j w i b a (v:tracks G p)(win:window G p h M B T q j w)(id:derives G (Le i (p 1)))
 (db:derives G (body_digit p i b))(da:derives G (arg_digit p i a)):derives G (request p i b a).
Proof.
 eapply (ArithmeticGuardedJointHistoryBudget.elapsed G i (p 1) _ id);intros J f m d eq;rewrite request_ren.
 eapply (at_elapsed J (ren f p)(rn f h)(rn f M)(rn f B)(rn f T)(ren f q)(rn f j)(rn f w)(rn f i)d(rn f b)(rn f a)
 (tracks_up _ _ _ _ m v)(window_up _ _ _ _ _ _ _ _ _ _ _ m win)(m _ id));[move_digit m db|move_digit m da|exact eq].
Qed.
Theorem supply G p h M B T q j w (v:tracks G p)(win:window G p h M B T q j w):service G p.
Proof. intros J f m i b a;exact (at_index J (ren f p)(rn f h)(rn f M)(rn f B)(rn f T)(ren f q)(rn f j)(rn f w)i b a (tracks_up _ _ _ _ m v)(window_up _ _ _ _ _ _ _ _ _ _ _ m win)). Qed.
Theorem result G N p h M B T q j w i b a t u L (v:fixed G N p)(win:window G p h M B T q j w)(src:derives G (data p i b a t u L)):
 derives G (Eq u (p 10)).
Proof. exact (ArithmeticGuardedJointHistories.result _ _ _ _ _ _ _ _ _ v (supply _ _ _ _ _ _ _ _ _ (fixed_tracks _ _ _ v) win) src). Qed.
End ArithmeticGuardedJointHistoryFunding.
Print Assumptions ArithmeticGuardedJointHistoryFunding.supply.
Print Assumptions ArithmeticGuardedJointHistoryFunding.result.
