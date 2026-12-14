(** Buy the two real pass graphs before paying for the query history.
    The exact signed source, the registered operand, and the final
    query tables then inhabit the very observer used by the history. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedLive ArithmeticLiftedPassSupply ArithmeticParallelPassObservation
 ArithmeticDevelopedBookedObserver ArithmeticDevelopedBookedChart ArithmeticDevelopedIndexedLive ArithmeticFusedSelectedIndexedEndpoint
 ArithmeticFusedSelectedObserver ArithmeticFusedSelectedIndexedAccepted ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedLambdaWorker ArithmeticFusedSelectedIndexedLambda ArithmeticFusedSelectedIndexedPacket
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedBooked.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation actual:=ArithmeticFusedSelectedIndexedWorker.actual. Local Abbreviation slots:=ArithmeticFusedSelectedIndexedWorker.slots. Local Abbreviation source:=ArithmeticFusedSelectedIndexedLambda.source.
Local Abbreviation original:=ArithmeticFusedSelectedIndexedLambdaWorker.original. Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use.
Local Abbreviation event:=ArithmeticDevelopedIndexedLive.origin. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation insert:=ArithmeticLiftedPassSupply.insert.
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation pass:=ArithmeticFusedSelectedIndexedPacket.pass. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Definition controls G X q q' n y d result(E:forall j,q' j=q j)(consume:endpoint G X q n y d result):endpoint G X q' n y d result.
Proof. intros J f step Z P w base Q U D V T mark oh th flag m eq depth;apply(consume J f step Z P w base Q U D V T mark oh th flag m);[intro j;rewrite eq,E;reflexivity|exact depth]. Defined.
Definition certified G X Z r d y W R:=forall I M J f s o p B mark out extra a result,mv G J f->
 (forall j,s j=rn f(slots X r d y W R I M j))->ArithmeticFusedSelectedObserver.packet J p s o extra B mark out->
 ArithmeticFusedSelectedIndexedWorker.client ArithmeticFusedSelectedIndexedAccepted.accepted J X Z r f s o p B mark out a result->derives J result.
Theorem acquire G X Z r d y W R q result (launch:certified G X Z r d y W R)
 (clock:derives G(frame q))(go:endpoint G X q(r 0)y d result):
 event G X X(r 0)(r 1)(r 6)(r 4)(r 8)(r 9)(r 10)(r 11)(r 12)d y W R q result.
Proof.
 intros I M J f s o p B mark out m E owner packet live stamp.
 pose proof(m _ clock)as clock0;rewrite ArithmeticParallelPassObservation.frame_rename in clock0.
 eapply(ArithmeticDevelopedBookedObserver.buy J p s o(rr f q)B mark out(rename_formula f result)packet clock0).
 intros K k A B0 more;cbn zeta;intros obs ready enabled fixed.
 pose(fk:=fun j=>k(f j));pose(move:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose(q0:=rr k(rr f q));pose(ss:=rr k s);pose(oo:=rr k o);pose(pp:=insert(rr k p)(q0 2)(q0 1)A B0).
 assert(fields:forall j,ss j=rn fk(slots X r d y W R I M j)).
 { intro j;unfold ss,rr;rewrite E;exact(rename_term_comp _ k f). }
 assert(zero:ss 32=Zero)by(exact(fields 32)).
 assert(scheduled:derives K(booked(pass(keep pp ss oo)pp)q0(ss 9)(ss 26)(ss 36)(rn k mark)Zero(rn k out))).
 { rewrite <-zero;apply and_intro;[exact ready|apply and_intro;assumption]. }
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply(launch I M K fk ss oo pp(rn k B)(rn k mark)(rn k out)_ pp(rename_formula fk result)move fields obs).
 eapply ArithmeticFusedSelectedIndexedEndpoint.client_at;[exact zero|exact scheduled|].
 rewrite(fields 26),(fields 36),(fields 9);eapply controls;[intro j;exact(rename_term_comp(q j)k f)|].
 exact(ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ move go).
Qed.
Theorem lambda G X Z r d y W R q cash result (S:derives G(actual X Z r))(C:derives G(source X(original r)(r 3)cash))
 (clock:derives G(frame q))(go:endpoint G X q(r 0)y d result):
 event G X X(r 0)(r 1)(r 6)(r 4)(r 8)(r 9)(r 10)(r 11)(r 12)d y W R q result.
Proof.
 eapply(acquire G X Z r d y W R q result);[|exact clock|exact go].
 intros I M J f s o p B mark out extra a target later fields packet use.
 exact(ArithmeticFusedSelectedIndexedLambdaWorker.at_worker G X Z r d y W R I M J f s o p B mark out extra a cash target S C later fields packet use).
Qed.
End ArithmeticFusedSelectedIndexedBooked.
Print Assumptions ArithmeticFusedSelectedIndexedBooked.lambda.
