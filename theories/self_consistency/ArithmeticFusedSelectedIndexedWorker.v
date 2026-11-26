(** Read the two signed original judgments at the physical worker's own
    coordinates. No comparison of independently chosen marks is involved. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticFusedSelectedIndexedPacket ArithmeticFusedSelectedIndexedLaunch ArithmeticFusedSelectedIndexedAccepted ArithmeticFusedSelectedLive ArithmeticFusedSelectedObserver
 ArithmeticOffsetSubstitutionSetup ArithmeticDevelopedIndexedResources ArithmeticDevelopedIndexedRank ArithmeticSourceModelWitnesses ArithmeticRankStampWitness ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedWorker.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation setup:=ArithmeticDevelopedIndexedResources.fields. Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep.
Local Abbreviation pass:=ArithmeticFusedSelectedIndexedPacket.pass. Local Abbreviation report:=ArithmeticFusedSelectedIndexedLaunch.report.
Local Abbreviation room:=ArithmeticRankStampWitness.carrier. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Definition pair n k C D T rootT u V l h arg hf i (j:nat):=nth j[n;k;C;D;T;rootT;u;V;l;h;arg;hf;i]Zero.
Definition actual X Z (r:fs):=And(ready X)(And(graph X Z)(And(ty(obs X)(r 0)(r 3)(r 6)(r 7))
 (And(signed X Z(r 0)(r 3)(r 6)(r 7)(r 12)(r 10)(r 11))(And(ty(obs X)(Succ(r 0))(r 2)(r 4)(r 5))
 (And(nf(obs X)(Succ(r 0))(r 4))(And(signed X Z(Succ(r 0))(r 2)(r 4)(r 5)Zero(r 8)(r 9))
 (sel(obs X)(selections X)(Succ(r 0))(r 1)(r 4)(r 8)(r 12)))))))).
Lemma actual_ren X Z r f:rename_formula f(actual X Z r)=actual(ren f X)(rn f Z)(rr f r).
Proof. unfold actual,sel;cbn[rename_formula];rewrite ArithmeticSelectedStampLeaves.ready_ren,ArithmeticFusedSelectedTypedMarkTable.model_ren,!ArithmeticTypedEnvironmentSyntax.typing_rename,
 !ArithmeticFusedSelectedTypedMarkWitness.signed_ren,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.
Definition slots X(r:fs)d y W R I M:=ArithmeticDevelopedIndexedRank.slots X X(r 0)(r 1)(r 6)(r 4)(r 8)(r 9)(r 10)(r 11)(r 12)d y W R I M.
Definition client (contract:forall G (X:settings)(Z:term)(P:ArithmeticOffsetSubstitutionSetup.parameters)(w p:fs)(D V T y m d oh th g h:term)(result:formula),Type)
 G X Z(r:fs)f s o p B mark out a result:=let z:=rn f Z in let w:=setup s(rn f(r 2))z B Zero in
 forall K k P,mv G K k->contract K(ren k(ren f X))(rn k z)P(rr k w)(rr k(pass(keep p s o)a))(rn k(rn f(r 3)))(rn k(rn f(r 7)))(rn k(rn f(r 5)))
 (rn k(s 36))(rn k mark)(rn k(s 9))(rn k(s 12))(rn k(s 33))(rn k(s 32))(rn k out)(rename_formula k result).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem at_worker G X Z r d y W R I M J f s o p B mark out extra a result
 (S:derives G(actual X Z r))(later:mv G J f)(E:forall j,s j=rn f(slots X r d y W R I M j))(F:packet J p s o extra B mark out)
 (use:client report J X Z r f s o p B mark out a result):derives J result.
Proof.
 pose(here:=later _ S);rewrite actual_ren in here;pose(Y:=ren f X);pose(z:=rn f Z);pose(w:=setup s(rn f(r 2))z B Zero).
 eapply(ArithmeticFusedSelectedIndexedPacket.at_packet J Y z p s o extra B mark out(rn f(r 2))(rn f(r 3))(rn f(r 7))(rn f(r 5))a result F).
 - get here.
 - get here.
 - exact(E 0).
 - change(derives J(ty(obs Y)(s 26)(rn f(r 3))(s 17)(rn f(r 7))));rewrite(E 26),(E 17);get here.
 - change(derives J(signed Y z(s 26)(rn f(r 3))(s 17)(rn f(r 7))(s 10)(s 11)(s 12)));rewrite(E 26),(E 17),(E 10),(E 11),(E 12);get here.
 - change(derives J(ty(obs Y)(s 29)(rn f(r 2))(s 30)(rn f(r 5))));rewrite(E 29),(E 30);get here.
 - change(derives J(nf(obs Y)(s 29)(s 30)));rewrite(E 29),(E 30);get here.
 - change(derives J(signed Y z(s 29)(rn f(r 2))(s 30)(rn f(r 5))Zero(s 31)(s 33)));rewrite(E 29),(E 30),(E 31),(E 33);get here.
 - change(derives J(sel(obs Y)(selections Y)(s 29)(s 34)(s 30)(s 31)(s 10)));rewrite(E 29),(E 34),(E 30),(E 31),(E 10);get here.
 - exact use.
Qed.
End ArithmeticFusedSelectedIndexedWorker.
Print Assumptions ArithmeticFusedSelectedIndexedWorker.at_worker.
