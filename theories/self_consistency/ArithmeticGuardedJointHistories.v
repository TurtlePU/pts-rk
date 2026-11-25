(** A normal ordinary substitution of terminal operand digits determines
    the greedy endpoint at every earlier simultaneous substitution.
    The only auxiliary traces used by induction have unrestricted ends. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticInductionSyntax ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation
 ArithmeticNormalHistorySyntax ArithmeticBoundedDigitSubstitution ArithmeticFusedZeroFrameWitnesses ArithmeticGuardedJointHistorySyntax
 ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistoryReturn.
Module ArithmeticGuardedJointHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax
 ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply.
Local Abbreviation rn:=rename_term. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac move_data m h:=let z:=fresh in pose proof (m _ h) as z;rewrite data_ren in z;exact z.
Local Ltac move_pass m h:=let z:=fresh in pose proof (m _ h) as z;rewrite actual_rename in z;exact z.
Local Ltac move_level m h:=let z:=fresh in pose proof (m _ h) as z;rewrite level_ren in z;exact z.
Definition at_request G N p i b a t u L c x {ordinary}(v:observed G N p ordinary)(old:derives G (level p i))(d:derives G (data p (Succ i)b a t u L))
 (eb:derives G (actual (observer Body p)(Succ(p 0))b c))(ea:derives G (actual (observer Argument p)(p 0)a x))(r:derives G (request p i c x)):
 derives G (Eq u (p 10)).
Proof.
 eapply (open_rows G p i c x _ r);intros J f m w z H e.
 eapply (ArithmeticGuardedJointHistoryReturn.compare J _ (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L)(rn f c)(rn f x)w z H
 (raise_observed _ _ _ _ _ m v));[move_level m old|move_data m d|exact e|move_pass m eb|move_pass m ea].
Qed.
Definition at_body G N p i b a t u L c {ordinary}(v:observed G N p ordinary)(s:service G p)(old:derives G (level p i))(d:derives G (data p (Succ i)b a t u L))
 (dc:derives G (body_digit p i c))(eb:derives G (actual (observer Body p)(Succ(p 0))b c)):derives G (Eq u (p 10)).
Proof.
 eapply (prior_arg G p i a _ (arg_rows _ _ _ v));[field d|field d|];intros J f m x dx ea.
 eapply (at_request J _ (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L)(rn f c)x (raise_observed _ _ _ _ _ m v));
 [move_level m old|move_data m d|move_pass m eb|exact ea|].
 apply (s J f m).
 - apply ArithmeticCallBounds.forget_successor;exact (m _ (and_left _ _ _ d)).
 - pose proof (m _ dc) as h;unfold body_digit in h;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in h;exact h.
 - exact dx.
Qed.
Definition at_source G N p i b a t u L {ordinary}(v:observed G N p ordinary)(s:service G p)(old:derives G (level p i))(d:derives G (data p (Succ i)b a t u L)):
 derives G (Eq u (p 10)).
Proof.
 eapply (prior_body G p i b _ (body_rows _ _ _ v));[field d|field d|];intros J f m c dc eb.
 eapply (at_body J _ (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L)c (raise_observed _ _ _ _ _ m v)(raised _ _ _ _ m s));
 [move_level m old|move_data m d|exact dc|exact eb].
Qed.
Definition next G N p i {ordinary}(v:observed G N p ordinary)(s:service G p)(old:derives G (level p i)):derives G (level p (Succ i)).
Proof. apply introduce;intros J f m b a t u L d;eapply (at_source J _ (ren f p)(rn f i)b a t u L (raise_observed _ _ _ _ _ m v)(raised _ _ _ _ m s));[move_level m old|exact d]. Qed.
Theorem all G N p (v:fixed G N p)(s:service G p):derives G (All (predicate p)).
Proof.
 apply induct;[apply level_bounded|rewrite pred_inst;exact (zero G N p v)|].
 rewrite pred_next;apply all_intro,imp_intro.
 match goal with |-derives (?h::_) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G h) end.
 eapply (next _ _ (ren S p)(Var 0)(raise _ _ _ _ _ m v)(raised _ _ _ _ m s));apply here.
Qed.
Theorem result G N p i b a t u L (v:fixed G N p)(s:service G p)(d:derives G (data p i b a t u L)):derives G (Eq u (p 10)).
Proof. pose proof (all_elim _ _ i (all G N p v s)) as h;rewrite pred_inst in h;exact (use _ _ _ _ _ _ _ _ h d). Qed.
End ArithmeticGuardedJointHistories.
Print Assumptions ArithmeticGuardedJointHistories.result.
