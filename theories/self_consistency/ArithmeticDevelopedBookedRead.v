(** Read a classifier on the very trace paid for by the source window.
    The number of steps is fixed before choosing the endpoint. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSourceLocations ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticProjectedSweepWindow ArithmeticProjectedNormalSweeps ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticCapturedBetaEndpoint ArithmeticCapturedBinderRows ArithmeticCapturedApplicationOrigin
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPolicy ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticLiftedPassInvariant ArithmeticFusedSelectedQueryCall
 ArithmeticDevelopedBookedChart ArithmeticDevelopedCompactPackage ArithmeticDevelopedProjectedHistory ArithmeticDevelopedProjectedRead ArithmeticProjectedSweepTerms ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedBookedRead.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation tbl:=ArithmeticParallelPassBounds.ready. Local Abbreviation act:=ArithmeticParallelPassBounds.acted. Local Abbreviation sh:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation gate:=ArithmeticUniformSweepSite.allowed. Local Abbreviation rules:=ArithmeticUniformSweepProvenance.rules.
Local Abbreviation clocked:=ArithmeticFusedOccurrenceCopyPolicy.observed. Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation trace:=ArithmeticProjectedSweepTerms.result.
Definition offer G K n k u t y X:=forall J f elapsed z,mv G J f->derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)elapsed z)->derives J(rename_formula f X).
Lemma control f v pass i:rn f(sh(dst v)pass i)=sh(dst(rn f v))(act f pass)i.
Proof. rewrite ArithmeticCapturedApplicationOrigin.shared_at;unfold dst;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma booked_control p q q' d n t l g h (E:forall i,q i=q' i):booked p q d n t l g h=booked p q' d n t l g h.
Proof. unfold booked;rewrite(ArithmeticLiftedPassInvariant.ready_ext p p q q' (fun _=>eq_refl) E),(ArithmeticFusedSelectedQueryCall.active_control p q q' d n t g E);reflexivity. Qed.
Lemma gate_control P p q q' (E:forall i,q i=q' i):gate P p q=gate P p q'.
Proof. unfold gate;apply ArithmeticRankedOccurrenceInduction.test_ext;intros [|[|[|[|[|[|[|[|j]]]]]]]];first[apply E|reflexivity]. Qed.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Theorem run G K Q P e mid len v pass p n k u t y d l h X (q:=sh(dst v)pass)
 (w:paid G e mid len v)(tables:derives G(tbl(dst v)pass))(nn:derives G(Le n(src mid)))(raw:val G(src mid)n k u t y)(deadline:derives G(Le d len))
 (live:derives G(booked p q d n y l Zero h))(perm:derives G(gate P p q))(tree:derives G(good Q p n y l))(alg:rules(clocked Q P))
 (MK:derives G(conditions K))(fund:derives G(ArithmeticDevelopedCompactPackage.funded v K))(go:offer G K n k u t y X):derives G X.
Proof.
 eapply(ArithmeticDevelopedProjectedHistory.walk G e mid len v pass n k u t y X w tables nn raw).
 intros J f z H m tr. unfold dst in tr;rewrite ArithmeticTermTowerBounds.iterate_rename in tr.
 pose(win:=ArithmeticProjectedNormalSweeps.window_up _ _ _ _ _ _ _ m w).
 pose(value:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ J f m raw);rewrite ArithmeticProjectedNormalSweeps.source_ren in value.
 pose proof(m _ live)as base;rewrite ArithmeticDevelopedBookedChart.booked_ren in base;cbn[rename_term]in base.
 pose(eq:=control f v pass);rewrite(booked_control _ _ _ _ _ _ _ _ _ eq)in base.
 pose proof(m _ perm)as access;rewrite ArithmeticUniformSweepSite.allowed_ren,(gate_control _ _ _ _ eq)in access.
 eapply(ArithmeticDevelopedProjectedRead.row_with J(rename_parameters f K)Q P _(moved f mid)(rn f len)(rn f v)(act f pass)(rr f p)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)z H(rn f d)(rn f l)Zero(rn f h)_ win).
 - pose proof(m _ tables)as B;rewrite ArithmeticParallelPassBounds.ready_rename in B;unfold dst in B;rewrite ArithmeticTermTowerBounds.iterate_rename in B;exact B.
 - pose proof(m _ nn)as B;cbn[rename_formula]in B;rewrite ArithmeticProjectedNormalSweeps.source_ren in B;exact B.
 - exact value.
 - exact tr.
 - exact alg.
 - exact(and_left _ _ _ (and_right _ _ _ base)).
 - exact(and_right _ _ _ (and_right _ _ _ base)).
 - exact(m _ deadline).
 - exact access.
 - exact(and_left _ _ _ base).
 - lift m tree ArithmeticFusedOccurrenceCopyTreeLive.good_ren.
 - lift m MK conditions_rename.
 - lift m fund ArithmeticDevelopedCompactPackage.funded_ren.
 - intros L g elapsed more out;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticCapturedBetaEndpoint.model_comp in out;repeat rewrite rename_term_comp in out.
   exact(go L _ elapsed(rn g z)(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)out).
Qed.
End ArithmeticDevelopedBookedRead.
Print Assumptions ArithmeticDevelopedBookedRead.run.
