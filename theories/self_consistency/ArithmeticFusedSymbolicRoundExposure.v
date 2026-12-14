(** A counted head path to a product is sufficient to expose a product
    in an actual greedy history by that many rounds. Both remaining
    component histories use the same physical pass table and suffix length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHeadPathProgram ArithmeticNormalizedFacts ArithmeticProjectedRawInput ArithmeticSubstitutionModelRecovery
 ArithmeticGuardedHeadStorePath ArithmeticParallelPassObservation ArithmeticObservedPassScope ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticFusedSymbolicRoundHeadStore ArithmeticFusedSymbolicRoundExposureSyntax ArithmeticFusedSymbolicRoundExposureRun ArithmeticFusedSymbolicDevelopedHead
 ArithmeticGreedyProductProjection ArithmeticGreedyProductExposure ArithmeticFusedSymbolicFixedHistory ArithmeticFusedSymbolicFixedSlice ArithmeticFusedZeroSelection ArithmeticCallBounds
 ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses ArithmeticDomainSyntax ArithmeticTermTowerBounds.
Module ArithmeticFusedSymbolicRoundExposure.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pi:=(binary TPi). Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mod W R:=(model W R (Succ W)).
Local Abbreviation norm W R N T:=(ArithmeticNormalizedFacts.model N R (Succ W)T(Succ N)). Local Abbreviation head N T P H:=(ArithmeticHeadPathProgram.model P T (Succ N)H).
Local Abbreviation cap:=ArithmeticFusedSymbolicRoundHeadStore.capacity. Local Abbreviation cost:=ArithmeticObservedPassScope.cost. Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum. Local Abbreviation slots:=ArithmeticFusedSymbolicRoundExposureRun.slots.
Local Abbreviation result:=ArithmeticGreedyProductProjection.projected.
Definition project G q n t z l L j a b (mq:derives G (frame q))(h:derives G (hist (q 0)(q 5)n t z l L))(index:derives G (Le j l))
 (d:derives G (digit L (Succ(q 0))j(pi a b))):derives G (result (q 0)(q 5)n a b z j).
Proof.
 pose (s:=ArithmeticGreedyProductExposure.slots q n L l z a b (q 5)).
 assert (support:derives G (ArithmeticFusedSymbolicFixedHistory.support s)).
 { apply and_intro;[exact mq|apply and_intro;[exact (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ h)|apply and_intro;
 [exact (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h)|exact (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)]]]. }
 pose proof (all_elim _ _ j (ArithmeticFusedSymbolicFixedHistory.all_rows false G s support)) as r;rewrite ArithmeticFusedSymbolicFixedSlice.inst_row in r.
 pose (bounds:=ArithmeticFusedSymbolicFixedHistory.bounds G s j TPi a b d).
 eapply (ArithmeticFusedSymbolicFixedSlice.use TPi G s j a b r);[apply ArithmeticCallBounds.forget_successor;exact (and_left _ _ _ bounds)|apply ArithmeticCallBounds.forget_successor;exact (and_right _ _ _ bounds)|exact index|exact d].
Qed.
Definition box (q:nat->term) n l:=sum [n;Exp(Succ(q 0));l].
Definition width q n l:=sum [cap(box q n l);cost q;low(box q n l);l].
Definition paid G q n t z l L k:derives G (ArithmeticFusedSymbolicRoundExposureRun.pay (slots q n t z l L (width q n l) Zero k Zero Zero (box q n l))q).
Proof. unfold ArithmeticFusedSymbolicRoundExposureRun.pay,slots;cbn [nth];repeat apply and_intro;first [unfold width;ArithmeticFusedZeroSelection.pick|unfold box;ArithmeticFusedZeroSelection.pick]. Qed.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Theorem expose G q W R N T P H n t z l L k A B Z (mq:derives G (frame q))(mr:derives G (mod W R))(mn:derives G (norm W R N T))(mh:derives G (head N T P H))
 (st:sc G n t)(clock:derives G (Le k l))(path:derives G (hp P H n t k(pi A B)))(history:derives G (hist (q 0)(q 5)n t z l L))
 (go:forall J f,ext G J f->forall j a b,derives J (Le j (rn f l))->derives J (Le (rn f l)(Add(rn f k)j))->
 derives J (digit (rn f L)(Succ(rn f(q 0)))j(pi a b))->derives J (result (rn f(q 0))(rn f(q 5))(rn f n)a b (rn f z)j)->
 derives J (rename_formula f Z)):derives G Z.
Proof.
 pose (C:=width q n l);pose (box0:=box q n l);eapply (ArithmeticFusedSymbolicRoundHeadStore.fresh G C);intros J f U Q D m md.
 pose proof (m _ mq) as mq0;rewrite ArithmeticParallelPassObservation.frame_rename in mq0.
 pose proof (m _ mr) as mr0;rewrite model_rename in mr0;pose proof (m _ mn) as mn0;rewrite ArithmeticNormalizedFacts.model_rename in mn0.
 pose proof (m _ mh) as mh0;rewrite ArithmeticHeadPathProgram.model_rename in mh0;pose proof (m _ path) as p0;rewrite ArithmeticHeadPathProgram.fact_rename,binary_rename in p0.
 pose proof (m _ history) as h0;rewrite ArithmeticNormalHistorySyntax.history_rename in h0.
 pose proof (m _ (paid G q n t z l L k)) as pr;rewrite ArithmeticFusedSymbolicRoundExposureRun.pay_ren in pr.
 pose (start:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st).
 pose (ineq:=ArithmeticNormalHistoryNodeSyntax.digit_range J (rn f L)(Succ(rn f(q 0)))(rn f l)(rn f t)(ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ h0)).
 assert (bn:derives J (Le (rn f n)(rn f box0))) by (field pr).
 assert (bt:derives J (Le (rn f t)(rn f box0))) by (eapply transitive;[exact ineq|field pr]).
 assert (bk:derives J (Le (rn f k)(rn f box0))) by (eapply transitive;[exact (m _ clock)|field pr]).
 assert (low0:derives J (Le(low(rn f box0))(rn f C))) by (rewrite <-ArithmeticSubstitutionModelRecovery.syntax_limit_rename;apply (m (Le(low box0)C));unfold C,width;ArithmeticFusedZeroSelection.pick).
 pose (scope:=ArithmeticProjectedRawInput.small J (rn f C)U(rn f n)(rn f t)(rn f box0)(and_left _ _ _ md)start (successor_right _ _ _ bn)(successor_right _ _ _ bt) low0).
 assert (cc:derives J (Le(cap(rn f box0))(rn f C))) by (field pr).
 pose (head0:=ArithmeticFusedSymbolicRoundHeadStore.recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mr0 mn0 mh0 md cc bn bt bk start p0).
 pose (p:=slots (ren f q)(rn f n)(rn f t)(rn f z)(rn f l)(rn f L)(rn f C)D(rn f k)U Q(rn f box0)).
 pose (win:=ArithmeticFusedSymbolicRoundExposureRun.run ArithmeticFusedSymbolicDevelopedHead.single J (ren f q)(rn f n)(rn f t)(rn f z)(rn f l)(rn f L)(rn f C)D(rn f k)U Q(rn f box0)(rn f A)(rn f B)
 md mq0 pr scope (m _ clock) head0 h0).
 eapply (ArithmeticFusedSymbolicRoundExposureSyntax.use J true p Zero Zero Zero _ win);intros K g more j a b found;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (mv:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m more);pose proof (mv _ mq) as fm;rewrite ArithmeticParallelPassObservation.frame_rename in fm.
 pose proof (mv _ history) as HH;rewrite ArithmeticNormalHistorySyntax.history_rename in HH.
 change (derives K (And (Le j(rn g(rn f l)))(And (Le(rn g(rn f l))(Add(rn g(rn f k)) j))(digit(rn g(rn f L))(Succ(rn g(rn f(q 0))))j(pi a b))))) in found;repeat rewrite rename_term_comp in found.
 pose (idx:=and_left _ _ _ found);pose (dig:=and_right _ _ _ (and_right _ _ _ found));eapply (go K _ mv j a b idx (and_left _ _ _ (and_right _ _ _ found)) dig).
 exact (project K (ren (fun i=>g(f i))q) _ _ _ _ _ j a b fm HH idx dig).
Qed.
End ArithmeticFusedSymbolicRoundExposure.
Print Assumptions ArithmeticFusedSymbolicRoundExposure.expose.
