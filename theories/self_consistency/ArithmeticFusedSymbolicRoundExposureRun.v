(** A bounded induction over the actual physical digits. Before exposure
    each round reduces the remaining head count. At exposure it retains
    the index, both product fields, and the unused part of the time bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHeadPathProgram ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticTermTowerBounds
 ArithmeticRankedHistoryDescent ArithmeticGuardedHistoryScope ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticBoundedDigitSubstitution ArithmeticObservedPassScope ArithmeticCallBounds
 ArithmeticFusedSymbolicRoundHeadStore ArithmeticFusedSymbolicRoundExposureStep ArithmeticFusedSymbolicRoundExposureSyntax ArithmeticGuardedHeadStorePath ArithmeticSourceModelWitnesses
 ArithmeticAdditionOrder ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedSymbolicRoundExposureRun.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFusedSymbolicRoundExposureSyntax.ArithmeticFusedSymbolicRoundExposureSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation digit:=ArithmeticRankedHistoryDescent.digit. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation single:=ArithmeticGuardedHeadStorePath.single.
Local Abbreviation mod:=ArithmeticFusedSymbolicRoundHeadStore.models. Local Abbreviation cap:=ArithmeticFusedSymbolicRoundHeadStore.capacity. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation current:=ArithmeticRankedHistoryDescent.current.
Definition pay (p q:nat->term):=And (Le(cap(p 11))(p 6))(And (Le (p 2)(p 11))(And (Le (Exp(Succ(p 0)))(p 11))(And (Le(p 4)(p 11))(And (Le(p 4)(p 6))(Le (cost q)(p 6)))))).
Lemma pay_ren p q f:rename_formula f (pay p q)=pay (ren f p)(ren f q).
Proof. unfold pay,cap;cbn [rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename,ArithmeticObservedPassScope.cost_ren;reflexivity. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition once (one:single) G p q i t y (M:derives G (mod(p 6)(p 9)(p 10)(p 7)))(mp:derives G (frame q))(price:derives G (pay p q))
 (hi:derives G (Le(Succ i)(p 4)))(sy:sc G (p 2)y)(o:derives G (obs q (p 2)t y))(d:derives G (digit p (Succ i)t))(d1:derives G (digit p i y))
 (old:derives G (choice p (Succ i)(p 2)t)):derives G (choice p i (p 2)y).
Proof.
 eapply or_elim;[exact old|apply or_left,here|]. eapply (use _ false p (Succ i)(p 2)t _ (here _ _));intros J f m k a b data;rewrite ArithmeticFusedSymbolicRoundExposureStep.choice_ren.
 match type of m with ext ?K J f=>assert (v:ext G J f) by (intros Z z;apply m,under;exact z) end.
 pose proof (v _ M) as mm;rewrite ArithmeticFusedSymbolicRoundHeadStore.models_ren in mm;pose proof (v _ mp) as m0;rewrite ArithmeticParallelPassObservation.frame_rename in m0.
 pose proof (v _ price) as pp;rewrite pay_ren in pp;pose proof (v _ o) as move;rewrite ArithmeticParallelPassObservation.obs_rename in move.
 pose proof (v _ d) as dd;unfold digit in dd;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in dd.
 pose (yb:=ArithmeticNormalHistoryNodeSyntax.digit_range G (p 3)(Succ(p 0)) i y d1).
 eapply (ArithmeticFusedSymbolicRoundExposureStep.row one J (ren f p)(ren f q)(rn f i)(rn f t)(rn f y) k a b mm m0);
 [field pp|field pp|eapply transitive;[exact (v _ yb)|field pp]|field pp|field pp|exact (v _ hi)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ v sy)|exact move|exact dd|exact data].
Qed.
Definition slots (q:nat->term)n t z l L C H k R T A i:=nth i [q 0;q 5;n;L;l;z;C;H;k;R;T;A;t]Zero.
Theorem run (one:single) G q n t z l L C H k R T A a b (M:derives G (mod C R T H))(mq:derives G (frame q))
 (paid:derives G (pay (slots q n t z l L C H k R T A)q))(st:derives G (fact R (Succ C) Scope [n;t]))
 (clock:derives G (Le k l))(start:derives G (hp C H n t k(pi a b)))(history:derives G (hist(q 0)(q 5)n t z l L)):
 derives G (won (slots q n t z l L C H k R T A)).
Proof.
 pose (p:=slots q n t z l L C H k R T A).
 assert (advance:ArithmeticRankedHistoryDescent.rule G motive p).
 { intros J f m i x y fit dx dy edge old.
   pose proof (m _ mq) as fq;rewrite ArithmeticParallelPassObservation.frame_rename in fq.
   pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicRoundHeadStore.models_ren in mm.
   pose proof (m _ paid) as pp;rewrite pay_ren in pp;pose proof (m _ history) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
   pose proof (m _ st) as scope;rewrite fact_rename in scope;pose (mr:=and_left _ _ _ mm).
   assert (room:derives J (Le(cost (ren f q))(rn f C))) by (field pp).
   pose (s:=ArithmeticGuardedHistoryScope.at_digit J (ren f q)(rn f C)(rn f R)(rn f n)(rn f t)(rn f z)(rn f l)(rn f L)i y
    fq mr room scope hh (ArithmeticCallBounds.forget_successor _ _ _ fit) dy).
   eapply (once one J (ren f p)(ren f q)i x y mm fq pp fit);[exists (rn f C),(rn f R);split;[exact mr|exact s]|apply or_right;exact edge|exact dx|exact dy|exact old]. }
 assert (seed:derives G (current motive p l t)).
 { apply or_right;eapply (live G p l n t k a b clock _ start). Unshelve. eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply reflexive]. }
 pose (end0:=ArithmeticRankedHistoryDescent.descend G motive p t advance history seed).
 eapply (ArithmeticFusedSymbolicRoundExposureStep.finish G p n z);[field M|field paid|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ history)|exact end0].
Qed.
End ArithmeticFusedSymbolicRoundExposureRun.
Print Assumptions ArithmeticFusedSymbolicRoundExposureRun.run.
