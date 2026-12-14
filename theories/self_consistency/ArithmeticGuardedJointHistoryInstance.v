(** Instantiate the bounded induction with three independently observed
    histories and two independently observed raw substitutions. Every
    auxiliary table is supplied by elementary arithmetic. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSourceBinderLayout ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticFusedZeroFrameWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticTypedSourceParallelContractum ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticTowerFixedIteration
 ArithmeticParallelRoundResources ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticProjectedRawInput ArithmeticGuardedSubstitutionSweep
 ArithmeticGuardedJointHistoryFrames ArithmeticGuardedJointHistoryTrace ArithmeticGuardedJointHistoryFunding ArithmeticGuardedJointHistoryAgreement.
Module ArithmeticGuardedJointHistoryInstance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticGuardedJointHistoryFrames.ArithmeticGuardedJointHistoryFrames.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation seg:=ArithmeticTowerSyntax.segment. Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation last:=ArithmeticParallelRoundResources.last.
Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation scopes:=ArithmeticParallelPassBounds.scopes.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Definition slots (b a q:nat->term) M W R n k b0 b1 x0 x1 L K z i:=nth i
 ([n;k;b 0;L;a 0;K;W;R;runs M;q 4;z;scopes M;q 2;b 5;a 5;b1;x1;b0;x0]++
 flat_map (fun j=>[b j;a j;sh M q j])(seq 0 8)) Zero.
Record input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u:=Input {
 good_normal:derives G (conditions N); returned_normal:derives G (nf N n z);
 bmodel:derives G (frame b); amodel:derives G (frame a); omodel:derives G (frame o);
 bsteps:derives G (hist (b 0)(b 5)(Succ n)b0 b1 k L); asteps:derives G (hist (a 0)(a 5)n x0 x1 k K);
 osteps:derives G (pre (o 0)(o 5)n t u k);
 first_model:derives G (model S U (Succ S)); last_model:derives G (model V Y (Succ V));
 first_raw:derives G (raw S U b0 x0 t); last_raw:derives G (raw V Y b1 x1 z);
 tower:derives G (seg h M B T); room:derives G (Le (last (adv 155 j)k)h);
 start:derives G (digit T B j w); body_bound:derives G (Le (Add (Succ n)b0)w); arg_bound:derives G (Le (Add n x0)w) }.
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition move_input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u J f (m:mv G J f)
 (v:input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u):
 input J (rename_parameters f N)(ren f b)(ren f a)(ren f o)(rn f h)(rn f M)(rn f B)(rn f T)(rn f j)(rn f w)(rn f n)(rn f k)
 (rn f b0)(rn f b1)(rn f x0)(rn f x1)(rn f L)(rn f K)(rn f S)(rn f U)(rn f V)(rn f Y)(rn f t)(rn f z)(rn f u).
Proof.
 destruct v as [mN end0 mb ma mo hb ha ho ms0 mv0 rs rv sg rb st sb sa];constructor;
 first [lift m mN conditions_rename|lift m end0 ArithmeticHereditaryNormalSyntax.normal_rename|lift m mb frame_rename|lift m ma frame_rename|lift m mo frame_rename|
 lift m hb ArithmeticNormalHistorySyntax.history_rename|lift m ha ArithmeticNormalHistorySyntax.history_rename|lift m ho ArithmeticLambdaWorkerProfile.prefix_rename|
 lift m ms0 ArithmeticCheckerFacts.model_rename|lift m mv0 ArithmeticCheckerFacts.model_rename|lift m rs ArithmeticGuardedSubstitutionSweep.raw_ren|lift m rv ArithmeticGuardedSubstitutionSweep.raw_ren|
 lift m sg ArithmeticTowerRowSyntax.segment_rename|lift m st ArithmeticBoundedDigitSubstitution.bounded_digit_rename|exact (m _ sb)|exact (m _ sa)|
 let H:=fresh in pose proof (m _ rb) as H;unfold last in H;cbn [rename_formula rename_term] in H;rewrite ArithmeticTowerFixedIteration.advance_rename in H;exact H].
Defined.
Definition at_tables G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u W R q
 (v:input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u)(sb:sc G (Succ n)b0)(sa:sc G n x0)
 (pr:derives G (ready M q))(mr:derives G (model W R (Succ W)))(big:derives G (Le M W))(ve:derives G (Le V W)):derives G (Eq u z).
Proof.
 destruct v as [mN end0 mb ma mo hb ha ho ms0 mv0 rs rv sg rb st bs asz].
 pose (p:=slots b a q M W R n k b0 b1 x0 x1 L K z).
 assert (fixed0:fixed G N p).
 { constructor;[exact mN|exact end0|exact mb|exact ma|exact (ArithmeticTypedSourceParallelContractum.shared_model G M q pr)|exact mr|
 eapply and_left;do 2 eapply and_right;exact pr|exact hb|exact ha|].
 eapply ArithmeticModelCarrier.original_fact;[exact ve|exact mv0|exact mr|exact rv]. }
 assert (idx:derives G (Le j h)).
 { eapply transitive;[exact (ArithmeticSourceBinderLayout.increase G 0 155 j ltac:(lia))|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact rb]]. }
 pose (wle:=and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg idx) st)).
 assert (win:ArithmeticGuardedJointHistoryFunding.window G p h M B T q j w).
 { constructor;[constructor;reflexivity|exact pr|exact sg|exact big|exact rb|exact st|exact bs| |exact asz|].
 - destruct sb as [C [D [m d]]];exact (ArithmeticParallelPassExistence.scoped G C D M q (Succ n)b0 m pr (transitive _ _ _ _ bs wle) d).
 - destruct sa as [C [D [m d]]];exact (ArithmeticParallelPassExistence.scoped G C D M q n x0 m pr (transitive _ _ _ _ asz wle) d). }
 exact (ArithmeticGuardedJointHistoryAgreement.observed G N p h M B T q j w o S U t u fixed0 win mo ms0 rs ho).
Qed.
Definition choose_raw G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u q
 (v:input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u)(sb:sc G (Succ n)b0)(sa:sc G n x0)(pr:derives G (ready M q)):derives G (Eq u z).
Proof.
 eapply (ArithmeticProjectedRawInput.fresh G (Add M V));intros J f R m mr.
 eapply at_tables;[exact (move_input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u J f m v)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|
 lift m pr ArithmeticParallelPassBounds.ready_rename|exact mr|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Qed.
Theorem agree G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u
 (v:input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u)(sb:sc G (Succ n)b0)(sa:sc G n x0):derives G (Eq u z).
Proof.
 eapply (ArithmeticParallelPassModels.all_tables G M);intros J f q m bounds pr.
 eapply choose_raw;[exact (move_input G N b a o h M B T j w n k b0 b1 x0 x1 L K S U V Y t z u J f m v)|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sb)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sa)|exact pr].
Qed.
End ArithmeticGuardedJointHistoryInstance.
Print Assumptions ArithmeticGuardedJointHistoryInstance.agree.
