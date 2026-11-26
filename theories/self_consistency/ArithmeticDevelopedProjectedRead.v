(** A projected hidden classifier produces its original ReadN package
    from the occurrence invariant on the exact physical history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticProjectedSweepWindow ArithmeticProjectedSweepTerms
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticProjectedNormalSweeps ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedPrice ArithmeticDevelopedCompactPackage ArithmeticCapturedBinderRows ArithmeticCapturedBetaEndpoint ArithmeticDevelopedEndpoint ArithmeticTermTowerBounds ArithmeticNeutralTraceReadback
 ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice ArithmeticSourceModelWitnesses ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedLive
 ArithmeticUniformHistoryStamp ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticFusedOccurrenceCopyPolicy ArithmeticLiftedPassStorage
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopySweep ArithmeticLiftedPassInvariant ArithmeticFusedOccurrenceCopyHereditary.
Module ArithmeticDevelopedProjectedRead.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package. Local Abbreviation cost:=ArithmeticNeutralTraceReadback.budget. Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid.
Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation stamp:=ArithmeticFusedSelectedLive.exact_stamp. Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed.
Local Abbreviation booked:=ArithmeticLiftedPassStorage.ready. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Ltac lift m H law:=let a:=fresh in pose proof(m _ H)as a;rewrite law in a;exact a.
Definition offer G v n y z X:=forall J f bill,mv G J f->derives J(pkg bill(rn f n)(rn f y)(rn f z))->derives J(pay bill(it 850(rn f v)))->derives J(rename_formula f X).
Theorem at_source G Q P e mid len v pass p n k u t y z H cap l g h X (ctrl:=sh(dst v)pass)
 (w:paid G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y)(tr:derives G(trace(dst v)pass n y len z H))
 (algebra:rules(clocked Q P))(live:derives G(active p ctrl cap n y g))(literal:derives G(stamp p cap n y l g h))(budget:derives G(Le cap len))
 (permission:derives G(allowed P p ctrl))(supply:derives G(booked p ctrl))(tree:derives G(good Q p n y l))(go:offer G v n y z X):derives G X.
Proof.
 eapply(ArithmeticDevelopedEndpoint.paid G(clocked Q P)p ctrl n y z len H g cap X algebra (and_left _ _ _ live));[|exact(and_left _ _ _ tr)| |exact budget|].
 - apply ArithmeticFusedOccurrenceCopyPolicy.permit;[eapply and_left;eapply and_right;exact live|exact permission|exact supply].
 - pose(marked:=and_right _ _ _ literal).
   eapply(ArithmeticUniformHistoryStamp.pack _ _ _ _ _ _ l _ h);[exact(and_left _ _ _ literal)|apply and_intro;[exact(and_left _ _ _ marked)|]].
   apply ArithmeticLiftedPassInvariant.origin_in,ArithmeticFusedOccurrenceCopySweep.origin_in,ArithmeticFusedOccurrenceCopyDeep.install;
   [apply ArithmeticFusedOccurrenceCopyPolicy.origin_in;exact(and_right _ _ _ marked)|exact tree].
 - intros J f K pos digit m mk _ _ _ _ _ normal.
   pose(ww:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
   pose proof(m _ tables)as tb;rewrite ArithmeticParallelPassBounds.ready_rename in tb;unfold dst in tb;rewrite ArithmeticTermTowerBounds.iterate_rename in tb.
   pose proof(m _ tr)as steps;rewrite ArithmeticProjectedSweepTerms.result_ren in steps;unfold dst in steps;rewrite ArithmeticTermTowerBounds.iterate_rename in steps.
   pose(raw:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m value);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
   pose(out:=ArithmeticDevelopedProjectedHistory.read J _ (moved f mid)(rn f len)(rn f v)(act f pass)K(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)(rn f z)(rn f H)ww tb
   ltac:(pose proof(m _ nn)as bd;cbn [rename_formula]in bd;rewrite ArithmeticProjectedNormalSweeps.source_ren in bd;exact bd)raw steps mk normal).
   exact(go J f _ m(and_left _ _ _ out)(ArithmeticDevelopedProjectedPrice.fee _ _ _ _ _ _ _ _ steps)).
Qed.
Theorem row_with G K Q P e mid len v pass p n k u t y z H cap l g h X (ctrl:=sh(dst v)pass)
 (w:paid G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y)(tr:derives G(trace(dst v)pass n y len z H))
 (algebra:rules(clocked Q P))(live:derives G(active p ctrl cap n y g))(literal:derives G(stamp p cap n y l g h))(budget:derives G(Le cap len))
 (permission:derives G(allowed P p ctrl))(supply:derives G(booked p ctrl))(tree:derives G(good Q p n y l))(mk:derives G(conditions K))(compact:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:ArithmeticDevelopedCompactPackage.offer G K n k u t y z X):derives G X.
Proof.
 eapply(at_source G Q P e mid len v pass p n k u t y z H cap l g h X w tables nn value tr algebra
 live literal budget permission supply tree).
 intros J f bill m pack fee.
 pose(ww:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
 pose(raw:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m value);rewrite ArithmeticProjectedNormalSweeps.source_ren in raw.
 eapply(ArithmeticDevelopedCompactPackage.from_source J _ (moved f mid)(rn f len)(rn f v)(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)(rn f z)bill _ ww raw
 ltac:(lift m mk conditions_rename)ltac:(lift m compact ArithmeticDevelopedCompactPackage.funded_ren)pack fee).
 intros L a d more row;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in row;repeat rewrite rename_term_comp in row.
 exact(go L _ d(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)row).
Qed.
Theorem row_at G K Q P e mid len v pass p n k u t y z H cap l g h X (ctrl:=sh(dst v)pass)
 (w:paid G e mid len v)(tables:derives G(ready(dst v)pass))(nn:derives G(Le n(src mid)))(value:val G(src mid)n k u t y)(tr:derives G(trace(dst v)pass n y len z H))
 (sources:ArithmeticFusedOccurrenceCopyHereditary.sources Q P)(live:derives G(active p ctrl cap n y g))(literal:derives G(stamp p cap n y l g h))(budget:derives G(Le cap len))
 (permission:derives G(allowed P p ctrl))(supply:derives G(booked p ctrl))(tree:derives G(good Q p n y l))(mk:derives G(conditions K))(compact:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:ArithmeticDevelopedCompactPackage.offer G K n k u t y z X):derives G X.
Proof. exact(row_with G K Q P e mid len v pass p n k u t y z H cap l g h X w tables nn value tr
 (ArithmeticFusedOccurrenceCopyHereditary.rules Q P sources)live literal budget permission supply tree mk compact go). Qed.
End ArithmeticDevelopedProjectedRead.
Print Assumptions ArithmeticDevelopedProjectedRead.row_at.
