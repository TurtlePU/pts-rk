(** Construct the substitution at a pair of matching physical digits in a
    local model, lift its exact row into the fixed table, and run precisely
    the remaining passes. The output is never supplied by the caller. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticModelCarrier ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassObservation
 ArithmeticParallelRoundResources ArithmeticTowerFixedIteration ArithmeticTermTowerBounds ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticDigitBounds
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticProjectedRawInput ArithmeticFusedZeroFrameWitnesses
 ArithmeticGuardedSubstitutionSweep ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistorySupply ArithmeticGuardedJointHistoryTrace.
Module ArithmeticGuardedJointHistoryRaw.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedJointHistorySyntax.ArithmeticGuardedJointHistorySyntax ArithmeticGuardedJointHistorySupply.ArithmeticGuardedJointHistorySupply
 ArithmeticGuardedJointHistoryTrace.ArithmeticGuardedJointHistoryTrace.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation seg:=ArithmeticTowerSyntax.segment.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation last:=ArithmeticParallelRoundResources.last. Local Abbreviation adv:=ArithmeticTowerFixedIteration.advance.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation scopes:=ArithmeticParallelPassBounds.scopes.
Local Abbreviation scope:=ArithmeticParallelPassData.scope.
Definition pair p M q w i b a:=And (Le i (p 1))(And(body_digit p i b)(And(arg_digit p i a)
 (And(Le (Add (Succ(p 0))b) w)(And(scope M q (Succ(p 0))b)(And(Le (Add(p 0)a) w)(scope M q (p 0)a)))))).
Lemma pair_ren p M q w i b a f:rename_formula f (pair p M q w i b a)=pair (ren f p)(rn f M)(ren f q)(rn f w)(rn f i)(rn f b)(rn f a).
Proof. unfold pair,body_digit,arg_digit;cbn [rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,!ArithmeticParallelPassData.scope_rename;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Theorem construct G p h M B T q j w i b a (I:layout p M q)(mr:derives G (ready M q))(sg:derives G (seg h M B T))
 (rm:derives G (model (p 6)(p 7)(Succ(p 6))))(cap:derives G (Le M (p 6)))
 (room:derives G (Le (last (adv 155 j)i)h))(dw:derives G (digit T B j w))(d:derives G (pair p M q w i b a)):derives G (request p i b a).
Proof.
 pose (idx:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (adv 155 j) _) room).
 pose (top:=ArithmeticParallelRoundResources.jump 155 G h M B T j w sg idx dw).
 pose (high:=and_left _ _ _ (ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ sg idx) top)).
 assert (mb:derives G (model (scopes M)(q 2)(Succ(scopes M)))) by field mr.
 assert (sa:sc G (p 0)a) by (exists (scopes M),(q 2);split;[exact mb|field d]).
 assert (sb:sc G (Succ(p 0))b) by (exists (scopes M),(q 2);split;[exact mb|field d]).
 assert (nn:derives G (Le (p 0)w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field d]).
 assert (aa:derives G (Le a w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|field d]).
 assert (bb:derives G (Le b w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|field d]).
 eapply (ArithmeticProjectedRawInput.observe G w (p 0) Zero a b _ sa sb (ArithmeticOrderDeductions.zero G _) nn aa bb).
 intros J f x move v;rewrite request_ren. pose proof (move _ room) as hroom;unfold last in hroom;cbn [rename_formula rename_term] in hroom;rewrite ArithmeticTowerFixedIteration.advance_rename in hroom.
 pose proof (move _ top) as hd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTowerFixedIteration.advance_rename,ArithmeticTermTowerBounds.iterate_rename in hd.
 pose proof (move _ mr) as mr0;rewrite ArithmeticParallelPassBounds.ready_rename in mr0.
 pose proof (move _ sg) as sg0;rewrite ArithmeticTowerRowSyntax.segment_rename in sg0.
 pose proof (move _ d) as d0;rewrite pair_ren in d0.
 pose proof (move _ rm) as rm0;rewrite model_rename in rm0.
 pose proof (move _ high) as hi;cbn [rename_formula] in hi;rewrite ArithmeticTermTowerBounds.iterate_rename in hi.
 pose (I0:=layout_up _ _ _ f I).
 eapply (witness J (ren f p)(rn f h)(rn f M)(rn f B)(rn f T)(ren f q)(adv 155 (rn f j))(it 155 (rn f w))(rn f i)(rn f b)(rn f a)x I0 mr0 sg0 hroom hd).
 - apply (ArithmeticTermTowerBounds.sum_bound J (rn f (p 0))x (it 153 (rn f w)));[eapply transitive;[exact (move _ nn)|apply ArithmeticTermTowerBounds.increasing]|exact (ArithmeticProjectedRawInput.bound _ _ _ _ _ _ _ v)].
 - exact (ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ v).
 - destruct I0 as [r0 p0 s0 t0]. unfold inputs;do 3 (apply and_intro;[field d0|]);apply and_intro.
   + eapply ArithmeticModelCarrier.original_fact;[|exact (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ v)|exact rm0|exact (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ v)].
     eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 153 155);lia|eapply transitive;[exact hi|exact (move _ cap)]].
   + rewrite s0,t0;apply and_intro;field d0.
Qed.
End ArithmeticGuardedJointHistoryRaw.
Print Assumptions ArithmeticGuardedJointHistoryRaw.construct.
