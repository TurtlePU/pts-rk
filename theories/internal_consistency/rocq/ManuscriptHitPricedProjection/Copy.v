(** The physical recovery route depends only on the depth and the written
    certificate. Both prices are deductions in the same object EA. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticSuccessorDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptPassRounds Require RoundSlot.
From ManuscriptRoundPropagation Require Room.
From ManuscriptPhysicalSigned Require Recovery.
From ManuscriptUntaggedEquality Require Sites.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Lemma recycle G O H W R U P V K n x y z cap0
 (old:derives G(model W R(Succ W)))(source:derives G(TypingProgram.model O R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(target:derives G(TypingProgram.model V P(Succ U)K))
 (raw_room:derives G(Le(it 374 z)U))(six_room:derives G(Le(it 36 U)V))
 (depth:derives G(Le n z))(paid:derives G(Le cap0 z))(written:derives G(Sites.answer O H cap0 n x y)):
 derives G(Sites.answer V K cap0 n x y).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ written);intros J f k mv cap edge.
 rewrite Sites.answer_ren.
 pose proof(mv _ old)as o;pose proof(mv _ dst)as d;rewrite model_rename in o,d.
 pose proof(mv _ source)as src;pose proof(mv _ target)as tgt;rewrite model_ren in src,tgt.
 pose proof(mv _ raw_room)as raw;pose proof(mv _ six_room)as six;pose proof(mv _ depth)as nlim;
 cbn [rename_formula] in raw,six,nlim;rewrite ArithmeticTermTowerBounds.iterate_rename in raw,six.
 pose(b:=it 2(rename_term f z)).
 apply(Sites.put _ _ _ _ _ _ _ k cap).
 apply(Recovery.copy _ true _ _ _ _ b _ _ _ _ _ _ _ _ o src d tgt six).
 - eapply transitive;[|exact raw];unfold b;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply or_right;eapply transitive;[|exact raw];unfold b;change(derives J(Le(it 155(rename_term f z))(it 374(rename_term f z))));apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact(ArithmeticTermTowerBounds.sum_bound _ _ _ _ nlim (transitive _ _ _ _ cap(mv _ paid))).
 - exact edge.
Qed.
Print Assumptions recycle.
