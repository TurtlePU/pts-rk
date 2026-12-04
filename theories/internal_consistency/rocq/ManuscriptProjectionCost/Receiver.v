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
Lemma recycle G O H W R U P V K n x y z level
 (old:derives G(model W R(Succ W)))(source:derives G(TypingProgram.model O R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(target:derives G(TypingProgram.model V P(Succ U)K))
 (raw_room:derives G(Le(it (155+level) z)U))(six_room:derives G(Le(it 36 U)V))
 (depth:derives G(Le n(it level z)))(written:derives G(Sites.answer O H(it level z)n x y)):
 derives G(Sites.answer V K(it level z)n x y).
Proof.
 eapply(Sites.take _ _ _ _ _ _ _ _ written);intros J f k mv cap edge.
 rewrite Sites.answer_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose proof(mv _ old)as o;pose proof(mv _ dst)as d;rewrite model_rename in o,d.
 pose proof(mv _ source)as src;pose proof(mv _ target)as tgt;rewrite model_ren in src,tgt.
 pose proof(mv _ raw_room)as raw;pose proof(mv _ six_room)as six;pose proof(mv _ depth)as nlim;
 cbn [rename_formula] in raw,six,nlim;rewrite ArithmeticTermTowerBounds.iterate_rename in raw,six,nlim,cap.
 pose(b:=it 2(it level(rename_term f z))).
 apply(Sites.put _ _ _ _ _ _ _ k cap).
 apply(Recovery.copy _ true _ _ _ _ b _ _ _ _ _ _ _ _ o src d tgt six).
 - eapply transitive;[|exact raw];unfold b;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply or_right;exact raw.
 - exact(ArithmeticTermTowerBounds.sum_bound _ _ _ _ nlim cap).
 - exact edge.
Qed.
Lemma standard_raw G v z (fit:derives G(Le z(it 906 v))):derives G(Le(it 374 z)(Room.raw v)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.monotone,fit|apply reflexive]. Qed.
Lemma standard_six G v:derives G(Le(it 36(Room.raw v))(Room.six v)).
Proof. change(derives G(Le(it 1316 v)(it 1536 v)));apply ArithmeticTermTowerBounds.height_monotone;lia. Qed.
Definition late_raw v:=it 1686 v.
Definition late_six v:=it 1722 v.
Lemma processed_raw G v z (fit:derives G(Le z(it 1312 v))):derives G(Le(it 374 z)(late_raw v)).
Proof. exact(ArithmeticTermTowerBounds.monotone 374 _ _ _ fit). Qed.
Lemma processed_six G v:derives G(Le(it 36(late_raw v))(late_six v)).
Proof. apply reflexive. Qed.
Theorem next_digit G e i v next (valid:derives G(RoundSlot.valid e))
 (last:derives G(Le(RoundSlot.index e(e 0))(e 9)))(more:derives G(Le(Succ i)(e 0)))
 (current:derives G(RoundSlot.selected e i v))(after:derives G(RoundSlot.selected e(Succ i)next)):
 derives G(And(Le(Room.table_bill(late_raw v))next)(Le(Room.table_bill(late_six v))next)).
Proof.
 pose(pay:=Room.complete _ _ _ _ _ valid last more current after).
 apply and_intro;apply transitive with(t:=it 2048 v);try exact pay;apply Room.size;
 unfold late_raw,late_six,Room.marks;apply ArithmeticTermTowerBounds.height_monotone;lia.
Qed.
Print Assumptions recycle.
Print Assumptions next_digit.
