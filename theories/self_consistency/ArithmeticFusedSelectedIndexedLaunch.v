(** Allocate the source path and both fixed query graphs for the actual
    classifier. A client gets the physical observer with its tail wired,
    the exact marks and the original rooted source of either query book. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax
 ArithmeticSelectedStampWitness ArithmeticRankedRedexCases ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedOperandStart ArithmeticFusedSelectedQueryPolicy
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyTreeLive ArithmeticOffsetSubstitutionSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedLaunch.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation where0 X w:=(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)).
Local Abbreviation tab:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation typ:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer. Local Abbreviation ask:=ArithmeticFusedSelectedIndexedBasis.prices.
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)).
Definition locate(w:fs)path(j:nat):=match j with 14=>path|_=>w j end.
Lemma same_path w path j:j<>14->locate w path j=w j.
Proof. intros H;do 14(destruct j;[reflexivity|]);destruct j;[contradiction|reflexivity]. Qed.
Definition report G X Z P (w p:fs) D V T y m d oh th g h result:=
 forall K f w' base Q U,mv G K f->(forall j,j<>14->w' j=rn f(w j))->(forall j,base j=rn f(p j))->
 let Y:=ren f X in let Z':=rn f Z in let Pf:=rp f P in let o:=observer base Q U(cap Y w') in
 derives K(where0 Y w')->derives K(fund Y Pf w')->derives K(tab Y Z' Pf w' Q)->derives K(typ Y Z' w' U)->
 derives K(origin Y Z' w' o(rn f D)(rn f V)(rn f T)(rn f y)(rn f m)(rn f d)(rn f oh)(rn f th)(rn f g)(rn f h))->
 (ask K Y Pf w' o->derives K(good o(w' 3)(rn f y)(rn f m)))->derives K(rename_formula f result).
Theorem after_path G X Z P w p D V T y mark d oh th g h result
 (I:derives G(origin X Z w p D V T y mark d oh th g h))(paid:derives G(fund X P w))(path:derives G(where0 X w))
 (use:report G X Z P w p D V T y mark d oh th g h result):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedIndexedSupply.buy G X Z P w p);intros K f Q U A B mv0 tables.
 pose(Y:=ren f X);pose(ww:=rr f w);pose(pp:=rr f p);pose(Pf:=rp f P);pose(o:=observer pp Q U(cap Y ww)).
 pose proof(mv0 _ I) as inputs;rewrite ArithmeticFusedSelectedIndexedInitialize.origin_ren in inputs.
 pose proof(mv0 _ paid)as funds;rewrite ArithmeticFusedSelectedPathStart.funded_ren in funds.
 pose proof(mv0 _ path)as path0;rewrite ArithmeticFusedSelectedPath.model_ren,ArithmeticFusedSelectedPathStart.width_ren in path0.
 eapply(use K f ww pp Q U mv0);[reflexivity|reflexivity|exact path0|exact funds|eapply and_left;exact tables|eapply and_left;eapply and_right;exact tables|exact inputs|].
 intro law;eapply ArithmeticFusedSelectedIndexedInitialize.assembled;[exact inputs|exact funds|exact path0|exact tables|exact law].
Qed.
Theorem start G X Z P w p D V T y mark d oh th g h result (I:derives G(origin X Z w p D V T y mark d oh th g h))(F:derives G(fund X P w))
 (use:report G X Z P w p D V T y mark d oh th g h result):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticFusedSelectedPath.fresh G(ArithmeticFusedSelectedPath.capacity(width X w)))|].
 match goal with |-derives (?C::?L) _=>pose(J:=C::L);pose(m:=ArithmeticSourceModelWitnesses.under_binder G C);pose proof(and_right _ _ _ (here L C))as chart end.
 pose(q:=locate(rr S w)(Var 0));pose(Y:=ren S X);pose(P0:=rp S P).
 pose proof(m _ I)as inputs;rewrite ArithmeticFusedSelectedIndexedInitialize.origin_ren in inputs.
 pose proof(m _ F)as funds;rewrite ArithmeticFusedSelectedPathStart.funded_ren in funds.
 assert(path:derives J(where0 Y q))by(unfold shift_term in chart;rewrite ArithmeticFusedSelectedPathStart.width_ren in chart;exact chart).
 eapply(after_path J Y(rn S Z)P0 q(rr S p)(rn S D)(rn S V)(rn S T)(rn S y)(rn S mark)(rn S d)(rn S oh)(rn S th)(rn S g)(rn S h));[exact inputs|exact funds|exact path|].
 intros K k w' base Q U more ew ep;cbn zeta;intros paths funds0 table values old finish.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(f:=fun i=>k(S i)).
 eapply(use K f w' base Q U(ArithmeticSourceStageSelection.compose _ _ _ _ _ m more)).
 - intros j hj;rewrite ew by exact hj;unfold q;rewrite same_path by exact hj;exact(rename_term_comp (w j) k S).
 - intro j;rewrite ep;exact(rename_term_comp (p j) k S).
 - unfold Y in paths;rewrite ren_comp in paths;exact paths.
 - unfold Y,P0 in funds0;rewrite ren_comp,ArithmeticFusedSelectedPathStart.rp_comp in funds0;exact funds0.
 - unfold Y,P0 in table;rewrite ren_comp,ArithmeticFusedSelectedPathStart.rp_comp,rename_term_comp in table;exact table.
 - unfold Y in values;rewrite ren_comp,rename_term_comp in values;exact values.
 - unfold Y in old;rewrite ren_comp,!rename_term_comp in old;exact old.
 - unfold Y,P0 in finish;rewrite ren_comp,ArithmeticFusedSelectedPathStart.rp_comp,!rename_term_comp in finish;exact finish.
Qed.
End ArithmeticFusedSelectedIndexedLaunch.
Print Assumptions ArithmeticFusedSelectedIndexedLaunch.start.
