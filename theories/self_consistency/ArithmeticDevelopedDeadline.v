(** The classifier equals its readback at its paid parallel deadline,
    even if the original history runs longer. The unchanged suffix has
    the original stored length and its digit has the original product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOrderDifference ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitTotality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDevelopedPrefixClock ArithmeticDevelopedNormalDigit ArithmeticUniformHistoryNormal ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformStampObservers ArithmeticNormalCarrier ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation ArithmeticParallelNormalEndpoint
 ArithmeticLambdaWorkerProfile ArithmeticDomainSyntax.
Module ArithmeticDevelopedDeadline.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation pay:=ArithmeticUniformSweepSite.supplied. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition zero_normal G A p n t g X (mp:derives G(models p))(v:derives G(live A p Zero n t g))
 (go:forall J f K,mv G J f->derives J(conditions K)->derives J(nf K(rn f n)(rn f t))->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(Add(p 1)(ArithmeticNormalCarrier.limit(rank p))));intros J f R N T H m _ _ _ _ mk.
 eapply(go J f _ m mk);eapply(ArithmeticUniformHistoryNormal.read J A(ren f p)_ _ _ (rn f g));[lift m mp ArithmeticUniformStampObservers.models_ren|exact mk| | |lift m v ArithmeticUniformHistoryStamp.live_ren].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];rewrite <-ArithmeticUniformStampObservers.rank_ren,<-ArithmeticNormalCarrier.limit_rename;apply ArithmeticDigitBounds.extend_left.
Qed.
Definition at_index G A P p q n t end0 len H d g j cap z u (law:rules A)(mp:derives G(conditions P))(supplied:derives G(pay p q cap))(enable:derives G(allowed A p q))
 (h:derives G(hist(q 0)(q 5)n t end0 len H))(start:derives G(live A p cap n t g))(clock:derives G(Eq len(Add j cap)))
 (rd:derives G(read P n t d u))(named:derives G(digit H(Succ(q 0))j z)):derives G(And(Eq z u)(Eq end0 u)).
Proof.
 assert(idx:derives G(Le j len))by(eapply right_equality;[apply symmetry;exact clock|apply ArithmeticAdditionCancellation.extend_right]).
 pose(fq:=and_left _ _ _ (and_right _ _ _ supplied)).
 pose(v:=ArithmeticDevelopedPrefixClock.at_digit G A p q n t end0 len H g j cap j z Zero law supplied enable h start clock idx named
 (symmetry _ _ _(arithmetic _ _ (addition_zero j)))(zero _ _)).
 pose(suffix:=ArithmeticLambdaWorkerProfile.trim G(q 0)(q 5)n H j z end0(transitive _ _ _ _ idx(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ h))
 (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)named(ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ idx(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h))).
 eapply(zero_normal G A p n z g _ (and_left _ _ _ supplied)v);intros J f K m mk nz.
 pose(eq:=ArithmeticDevelopedNormalDigit.at_digit J(rename_parameters f P)K(ren f q)(rn f n)(rn f t)(rn f end0)(rn f len)(rn f H)(rn f j)(rn f z)(rn f d)(rn f u)
 ltac:(lift m mp conditions_rename)mk ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename)ltac:(lift m rd ArithmeticTypedSourcePackets.read_rename)
 ltac:(lift m h ArithmeticNormalHistorySyntax.history_rename)(m _ idx)ltac:(lift m named ArithmeticBoundedDigitSubstitution.bounded_digit_rename)nz).
 apply and_intro;[exact eq|eapply transitivity;[|exact eq]].
 eapply(ArithmeticParallelNormalEndpoint.from_normal J K(ren f q)_ _ _ (rn f j));[exact mk|lift m fq ArithmeticParallelPassObservation.frame_rename|exact nz|lift m suffix ArithmeticLambdaWorkerProfile.prefix_rename].
Qed.
Definition result G q end0 len H cap u F:=forall J f j,mv G J f->derives J(Le j(rn f len))->derives J(Eq(rn f len)(Add j(rn f cap)))->
 derives J(digit(rn f H)(Succ(rn f(q 0)))j(rn f u))->derives J(Eq(rn f end0)(rn f u))->derives J(rename_formula f F).
Theorem paid G A P p q n t end0 len H d g cap u F (law:rules A)(mp:derives G(conditions P))(supplied:derives G(pay p q cap))(enable:derives G(allowed A p q))
 (h:derives G(hist(q 0)(q 5)n t end0 len H))(start:derives G(live A p cap n t g))(time:derives G(Le cap len))(rd:derives G(read P n t d u))(go:result G q end0 len H cap u F):derives G F.
Proof.
 eapply ex_elim;[exact(ArithmeticOrderDifference.total G cap len time)|]. match goal with |-derives (?C::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G C);
 pose(bound:=and_left _ _ _ (here L C));pose(eq:=and_right _ _ _ (here L C))end.
 eapply ex_elim;[exact(ArithmeticDigitTotality.total _ (rn S H)(Succ(rn S(q 0)))(Var 0))|].
 match goal with |-derives (?C::map shift_formula ?L) _=>pose(more:=ArithmeticSourceModelWitnesses.under_binder L C);pose(named:=and_right _ _ _ (here(map shift_formula L)C))end.
 pose(mg:=join _ _ _ _ _ m more);pose(f:=fun k=>S(S k)).
 match goal with |-derives ?J _=>assert(clock:derives J(Eq(rn f len)(Add(Var 1)(rn f cap))))end.
 { unfold f;rewrite <-(rename_term_comp len S S),<-(rename_term_comp cap S S). eapply transitivity;[exact(more _ eq)|apply ArithmeticAdditionOrder.commutative]. }
 match goal with |-derives ?J _=>assert(fetch:derives J (digit(rn f H)(Succ(rn f(q 0)))(Var 1)(Var 0))) end.
 { unfold f;rewrite <-(rename_term_comp H S S),<-(rename_term_comp (q 0) S S);exact named. }
 pose(ans:=at_index _ A(rename_parameters f P)(ren f p)(ren f q)(rn f n)(rn f t)(rn f end0)(rn f len)(rn f H)(rn f d)(rn f g)(Var 1)(rn f cap)(Var 0)(rn f u)
 law ltac:(lift mg mp conditions_rename)ltac:(lift mg supplied ArithmeticUniformSweepSite.supplied_ren)ltac:(lift mg enable ArithmeticUniformSweepSite.allowed_ren)
 ltac:(lift mg h ArithmeticNormalHistorySyntax.history_rename)ltac:(lift mg start ArithmeticUniformHistoryStamp.live_ren)clock ltac:(lift mg rd ArithmeticTypedSourcePackets.read_rename)fetch).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go _ f(Var 1)mg);[unfold f;rewrite <-(rename_term_comp len S S);exact(more _ bound)|exact clock| |exact(and_right _ _ _ ans)].
 match goal with |-derives ?J _=>pose proof(eq_subst J (Var 0)(rn f u)(digit(shift_term(rn f H))(shift_term(Succ(rn f(q 0))))(Var 2)(Var 0)))as change end.
 unfold inst in change;rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,!instantiate_shift_term in change;exact(change(and_left _ _ _ ans)fetch).
Qed.
End ArithmeticDevelopedDeadline.
Print Assumptions ArithmeticDevelopedDeadline.paid.
