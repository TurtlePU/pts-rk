(** Endpoint of the initial physical acquisition. Both registered sources,
    the paid history, and the full tree refer to one actual observer and
    one mark. The represented source checker is the original checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSelectedStampWitness ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedPacket ArithmeticFusedSelectedIndexedAccepted
 ArithmeticFusedSelectedLive ArithmeticDevelopedBookedChart ArithmeticDevelopedIndexedResources ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedSelectedOperandLookup ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection.
Module ArithmeticFusedSelectedIndexedEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation path X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation aux:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin.
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)).
Local Abbreviation booked:=ArithmeticDevelopedBookedChart.booked. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation pass:=ArithmeticFusedSelectedIndexedPacket.pass.
Local Abbreviation client:=ArithmeticFusedSelectedIndexedWorker.client. Local Abbreviation accepted:=ArithmeticFusedSelectedIndexedAccepted.accepted.
Definition use G X(q:fs)n y d result:=forall J f (control:fs)Z P w base Q U D V T mark oh th flag,mv G J f->(forall i,control i=rn f(q i))->w 3=rn f n->
 let Y:=ren f X in let live:=observer base Q U(cap Y w)in
 derives J(path Y w)->derives J(fund Y P w)->derives J(book Y Z P w Q)->derives J(aux Y Z w U)->
 derives J(origin Y Z w live D V T(rn f y)mark(rn f d)oh th Zero flag)->
 derives J(booked live control(rn f d)(rn f n)(rn f y)mark Zero flag)->derives J(good live(rn f n)(rn f y)mark)->derives J(ArithmeticFusedPathDeclarationVariableLaw.law Y w)->derives J(rename_formula f result).
Definition later G X q n y d result K k(m:mv G K k)(go:use G X q n y d result):use K(ren k X)(rr k q)(rn k n)(rn k y)(rn k d)(rename_formula k result).
Proof.
 intros J f control Z P w base Q U D V T mark oh th flag more eq room;cbn zeta;intros path0 funds table values orig started tree decl.
 pose(fk:=fun i=>f(k i));rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ren_comp in path0,funds,table,values,orig,started,tree,decl;rewrite !rename_term_comp in orig,started,tree;rewrite rename_term_comp in room.
 repeat rewrite rename_term_comp in started;repeat rewrite rename_term_comp in orig;repeat rewrite rename_term_comp in tree.
 eapply(go J fk control Z P w base Q U D V T mark oh th flag(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more));[intro i;rewrite eq;exact(rename_term_comp(q i)f k)|exact room|exact path0|exact funds|exact table|exact values|exact orig|exact started|exact tree|exact decl].
Defined.
Theorem client_at G X Z r f(s o p:fs) B mark out a q result (limit:s 32=Zero)
 (H:derives G(booked(pass(keep p s o)a)q(s 9)(s 26)(s 36)mark Zero out))(go:use G(ren f X)q(s 26)(s 36)(s 9)result):
 client accepted G X Z r f s o p B mark out a result.
Proof.
 intros K k P move;intros J g w base Q U more ew ep;cbn zeta;intros path0 funds table values orig tree decl.
 pose(prev:=pass(keep p s o)a);pose(Y:=ren g(ren k(ren f X))).
 pose proof(move _ H)as prior;rewrite ArithmeticDevelopedBookedChart.booked_ren in prior.
 pose(live:=ArithmeticDevelopedBookedChart.on_chart K(rr k prev)(rr k q)(rn k(s 9))(rn k(s 26))(rn k(s 36))(rn k mark)Zero(rn k out)
   J g base Q U(cap Y w)more(fun i _=>ep i)prior).
 pose(use0:=later _ _ _ _ _ _ _ _ _ move go). rewrite limit in orig;cbn[rename_term]in orig.
 assert(depth:w 3=rn g(rn k(s 26)))by(exact(ew 3 ltac:(discriminate))).
 rewrite depth in tree.
 eapply(use0 J g(rr g(rr k q))(rn g(rn k(rn f Z)))(rp g P)w base Q U (rn g(rn k(rn f(r 3))))(rn g(rn k(rn f(r 7))))(rn g(rn k(rn f(r 5))))
 (rn g(rn k mark))(rn g(rn k(s 12)))(rn g(rn k(s 33)))(rn g(rn k out))more);[reflexivity|exact depth|exact path0|exact funds|exact table|exact values|exact orig|exact live|exact tree|exact decl].
Qed.
End ArithmeticFusedSelectedIndexedEndpoint.
Print Assumptions ArithmeticFusedSelectedIndexedEndpoint.client_at.
