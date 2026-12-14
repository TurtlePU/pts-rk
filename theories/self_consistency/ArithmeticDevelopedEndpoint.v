(** Normality at the first paid digit and at the actual end of any
    longer stored history. The initial term needs only its live stamp. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticOrderDifference ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticDigitTotality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDevelopedPrefixClock ArithmeticDevelopedNormalDigit ArithmeticUniformHistoryNormal ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance
 ArithmeticUniformStampObservers ArithmeticNormalCarrier ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation ArithmeticParallelNormalEndpoint
 ArithmeticLambdaWorkerProfile ArithmeticDomainSyntax ArithmeticDevelopedDeadline ArithmeticPositiveBinderSplit.
Module ArithmeticDevelopedEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation pay:=ArithmeticUniformSweepSite.supplied. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition at_digit G A p q n t end0 len H g j cap z X (law:rules A)(supplied:derives G(pay p q cap))(enable:derives G(allowed A p q))
 (h:derives G(hist(q 0)(q 5)n t end0 len H))(start:derives G(live A p cap n t g))(clock:derives G(Eq len(Add j cap)))
 (named:derives G(digit H(Succ(q 0))j z))
 (go:forall J f K,mv G J f->derives J(conditions K)->derives J(nf K(rn f n)(rn f z))->derives J(Eq(rn f end0)(rn f z))->
 derives J(nf K(rn f n)(rn f end0))->derives J(rename_formula f X)):derives G X.
Proof.
 assert(idx:derives G(Le j len))by(eapply right_equality;[apply symmetry;exact clock|apply ArithmeticAdditionCancellation.extend_right]).
 pose(fq:=and_left _ _ _ (and_right _ _ _ supplied)).
 pose(v:=ArithmeticDevelopedPrefixClock.at_digit G A p q n t end0 len H g j cap j z Zero law supplied enable h start clock idx named
 (symmetry _ _ _(arithmetic _ _ (addition_zero j)))(zero _ _)).
 pose(suffix:=ArithmeticLambdaWorkerProfile.trim G(q 0)(q 5)n H j z end0(transitive _ _ _ _ idx(ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ h))
 (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h)named(ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ idx(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ h))).
 eapply(ArithmeticDevelopedDeadline.zero_normal G A p n z g _ (and_left _ _ _ supplied)v);intros J f K m mk nz.
 pose(end_eq:=ArithmeticParallelNormalEndpoint.from_normal J K(ren f q)(rn f n)(rn f z)(rn f end0)(rn f j)mk
 ltac:(lift m fq ArithmeticParallelPassObservation.frame_rename) nz ltac:(lift m suffix ArithmeticLambdaWorkerProfile.prefix_rename)).
 eapply(go J f K m mk nz end_eq);exact(ArithmeticPositiveBinderSplit.eq_normal J K(rn f n)(rn f end0)(rn f z)end_eq nz).
Qed.
Definition result G q n end0 len H cap F:=forall J f K j z,mv G J f->derives J(conditions K)->
 derives J(Le j(rn f len))->derives J(Eq(rn f len)(Add j(rn f cap)))->
 derives J(digit(rn f H)(Succ(rn f(q 0)))j z)->derives J(nf K(rn f n)z)->
 derives J(Eq(rn f end0)z)->derives J(nf K(rn f n)(rn f end0))->derives J(rename_formula f F).
Theorem paid G A p q n t end0 len H g cap F (law:rules A)(supplied:derives G(pay p q cap))(enable:derives G(allowed A p q))
 (h:derives G(hist(q 0)(q 5)n t end0 len H))(start:derives G(live A p cap n t g))(time:derives G(Le cap len))
 (go:result G q n end0 len H cap F):derives G F.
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
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(at_digit _ A(ren f p)(ren f q)(rn f n)(rn f t)(rn f end0)(rn f len)(rn f H)(rn f g)(Var 1)(rn f cap)(Var 0)_ law
 ltac:(lift mg supplied ArithmeticUniformSweepSite.supplied_ren)ltac:(lift mg enable ArithmeticUniformSweepSite.allowed_ren)
 ltac:(lift mg h ArithmeticNormalHistorySyntax.history_rename)ltac:(lift mg start ArithmeticUniformHistoryStamp.live_ren)clock fetch).
 intros J k K mk mK nz eqz ne;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match type of fetch with derives ?C _=>assert(less:derives C (Le(Var 1)(rn f len)))end.
 { unfold f;rewrite <-(rename_term_comp len S S);exact(more _ bound). }
 pose proof(mk _ fetch)as found;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in found.
 pose proof(mk _ less)as le;pose proof(mk _ clock)as en;cbn [rename_formula rename_term]in le,en.
 rewrite !rename_term_comp in le,en,found,nz,ne,eqz.
 try rewrite (rename_term_comp cap k f) in en. cbn [rename_term] in found;rewrite (rename_term_comp (q 0) k f) in found. try rewrite (rename_term_comp end0 k f) in ne.
 eapply(go J _ K _ _ (join _ _ _ _ _ mg mk) mK le en found nz eqz ne).
Qed.
End ArithmeticDevelopedEndpoint.
Print Assumptions ArithmeticDevelopedEndpoint.paid.
