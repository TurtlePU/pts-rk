(** Positive-length histories of both operands may evolve before their
    last digit. Compare the caller's complete original history directly
    with a normal single sweep at the penultimate body and final argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceBinderLayout ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticTypedSourceParallelContractum ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticParallelRoundResources ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticProjectedRawInput ArithmeticParallelPassViewSyntax
 ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistoryFunding ArithmeticGuardedJointHistoryAgreement ArithmeticGuardedJointHistoryInstance ArithmeticFusedHigherJointHistories.
Module ArithmeticFusedHigherJointEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation one:=(Succ Zero).
Record input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u:=Input {
 normal_model:derives G (conditions N); final_subject:derives G (nf N n z); final_arg:derives G (nf N n x1);
 body_observer:derives G (frame b); arg_observer:derives G (frame a); caller:derives G (frame o); terminal:derives G (frame e);
 body_history:derives G (hist (b 0)(b 5)(Succ n)b0 b1 k L); arg_history:derives G (hist (a 0)(a 5)n x0 x1 k K);
 subject_history:derives G (pre (o 0)(o 5)n t u k); positive:derives G (Eq k (Succ i)); penultimate:derives G (digit L (Succ(b 0))one c);
 first_raw:derives G (sub o b0 x0 t); terminal_raw:derives G (sub e c x1 v); terminal_sweep:derives G (obs e n v z);
 tower:derives G (seg h M B T); room:derives G (Le (last (adv 155 j)k)h); start:derives G (digit T B j w);
 body_bound:derives G (Le (Add (Succ n)b0)w); arg_bound:derives G (Le (Add n x0)w) }.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition move_input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u J f (m:mv G J f)
 (I:input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u):
 input J (rename_parameters f N)(ren f b)(ren f a)(ren f o)(ren f e)(rn f h)(rn f M)(rn f B)(rn f T)(rn f j)(rn f w)(rn f n)(rn f k)(rn f i)
 (rn f b0)(rn f b1)(rn f x0)(rn f x1)(rn f L)(rn f K)(rn f c)(rn f t)(rn f v)(rn f z)(rn f u).
Proof.
 destruct I as [mn nz nx mb ma mo me hb ha ht kp dc rt rv step sg room0 start0 bs asz];constructor;
 first [lift m mn conditions_rename|lift m nz ArithmeticHereditaryNormalSyntax.normal_rename|lift m nx ArithmeticHereditaryNormalSyntax.normal_rename|
 lift m mb frame_rename|lift m ma frame_rename|lift m mo frame_rename|lift m me frame_rename|lift m hb ArithmeticNormalHistorySyntax.history_rename|
 lift m ha ArithmeticNormalHistorySyntax.history_rename|lift m ht ArithmeticLambdaWorkerProfile.prefix_rename|exact (m _ kp)|lift m dc ArithmeticBoundedDigitSubstitution.bounded_digit_rename|
 lift m rt ArithmeticParallelPassViewSyntax.contracted_rename|lift m rv ArithmeticParallelPassViewSyntax.contracted_rename|lift m step obs_rename|
 lift m sg ArithmeticTowerRowSyntax.segment_rename|lift m start0 ArithmeticBoundedDigitSubstitution.bounded_digit_rename|exact (m _ bs)|exact (m _ asz)|
 let H:=fresh in pose proof (m _ room0) as H;unfold last in H;cbn [rename_formula rename_term] in H;rewrite ArithmeticTowerFixedIteration.advance_rename in H;exact H].
Defined.
Definition at_tables G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u q R
 (I:input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u)(sb:sc G (Succ n)b0)(sa:sc G n x0)
 (pr:derives G (ready M q))(mr:derives G (model M R (Succ M))):derives G (Eq u z).
Proof.
 destruct I as [mn nz nx mb ma mo me hb ha ht kp dc rt rv step sg room0 start0 bs asz].
 pose (p:=ArithmeticGuardedJointHistoryInstance.slots b a q M M R n k b0 b1 x0 x1 L K z).
 assert (F:observed G N p false).
 { constructor;[exact mn|exact nz|exact mb|exact ma|exact (ArithmeticTypedSourceParallelContractum.shared_model G M q pr)|exact mr|
 eapply and_left;do 2 eapply and_right;exact pr|exact hb|exact ha|exact tt]. }
 assert (idx:derives G (Le j h)).
 { eapply transitive;[exact (ArithmeticSourceBinderLayout.increase G 0 155 j ltac:(lia))|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact room0]]. }
 pose (wle:=and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg idx) start0)).
 assert (win:ArithmeticGuardedJointHistoryFunding.window G p h M B T q j w).
 { constructor;[constructor;reflexivity|exact pr|exact sg|apply reflexive|exact room0|exact start0|exact bs| |exact asz|].
 - destruct sb as [C [D [m d]]];exact (ArithmeticParallelPassExistence.scoped G C D M q (Succ n)b0 m pr (transitive _ _ _ _ bs wle) d).
 - destruct sa as [C [D [m d]]];exact (ArithmeticParallelPassExistence.scoped G C D M q n x0 m pr (transitive _ _ _ _ asz wle) d). }
 pose (base:=ArithmeticFusedHigherJointHistories.at_one G N p e (e 2)(e 1)c v F me (and_left _ _ _ me) dc nx rv step).
 pose (tracks:=ArithmeticGuardedJointHistoryFunding.Tracks G p mb ma hb ha mr).
 pose (rows:=ArithmeticGuardedJointHistoryFunding.supply G p h M B T q j w tracks win).
 pose (level:=ArithmeticFusedHigherJointHistories.level_at G N p k i F rows base kp).
 exact (ArithmeticGuardedJointHistoryAgreement.from_level G N p h M B T q j w o (o 2)(o 1)t u F win level mo (and_left _ _ _ mo) rt ht).
Qed.
Definition with_ready G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u q
 (I:input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u)(sb:sc G (Succ n)b0)(sa:sc G n x0)(pr:derives G (ready M q)):derives G (Eq u z).
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G M);intros J f R m mr.
 eapply at_tables;[exact (move_input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u J f m I)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|lift m pr ArithmeticParallelPassBounds.ready_rename|exact mr].
Qed.
Theorem agree G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u
 (I:input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u)(sb:sc G (Succ n)b0)(sa:sc G n x0):derives G (Eq u z).
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G M);intros J f q m bounds pr.
 eapply with_ready;[exact (move_input G N b a o e h M B T j w n k i b0 b1 x0 x1 L K c t v z u J f m I)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact pr].
Qed.
End ArithmeticFusedHigherJointEndpoint.
Print Assumptions ArithmeticFusedHigherJointEndpoint.agree.
