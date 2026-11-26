(** Install the original ranked copy at the same physical source and
    destination marks. Pass graphs may already occupy coordinates 11--14;
    the source certificate uses the other lexical coordinates literally. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticUniformStampObservers
 ArithmeticRankStampWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedObserver ArithmeticFusedSelectedLive
 ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedIndexedLaunch ArithmeticDevelopedIndexedResources ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource
 ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedPacket.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation setup:=ArithmeticDevelopedIndexedResources.fields. Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep.
Local Abbreviation origin:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation report:=ArithmeticFusedSelectedIndexedLaunch.report.
Local Abbreviation room:=ArithmeticRankStampWitness.carrier. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Definition pass(p a:fs)(j:nat):=match j with 11|12|13|14=>a j|_=>p j end.
Definition prepare G X Z p s o extra B mark out C D U T a (S:packet G p s o extra B mark out)(w:=setup s C Z B Zero)
 (M:derives G(ready X))(chart:derives G(graph X Z))(size:s 0=room(obs X))
 (argT:derives G(ty(obs X)(w 3)D(w 5)U))(arg:derives G(signed X Z(w 3)D(w 5)U(w 7)(w 6)(s 12)))
 (bodyT:derives G(ty(obs X)(w 0)(w 1)(w 12)T))(bodyN:derives G(nf(obs X)(w 0)(w 12)))
 (body:derives G(signed X Z(w 0)(w 1)(w 12)T Zero(w 13)(s 33)))(select:derives G(sel(obs X)(selections X)(w 0)(w 4)(w 12)(w 13)(w 7))):
 derives G(origin X Z w(pass(keep p s o)a)D U T(s 36)mark(s 9)(s 12)(s 33)(s 32)out).
Proof.
 pose(cp:=ArithmeticDevelopedIndexedResources.certified G p s o extra B mark out C Z Zero S).
 pose(space:=ArithmeticFusedSelectedObserver.input_room _ _ _ _ _ _ _ _ S);rewrite size in space.
 pose(row:=and_left _ _ _ (and_left _ _ _ (ArithmeticFusedSelectedObserver.observed _ _ _ _ _ _ _ _ S))).
 unfold origin;repeat first[exact M|exact chart|exact(ArithmeticFusedSelectedObserver.graphs _ _ _ _ _ _ _ _ S)|exact space|exact argT|exact arg|exact bodyT|
 exact bodyN|exact body|exact select|exact(and_left _ _ _ cp)|exact(and_right _ _ _ cp)|exact row|apply and_intro].
Qed.
Theorem at_packet G X Z p s o extra B mark out C D U T a result (S:packet G p s o extra B mark out)(w:=setup s C Z B Zero)
 (M:derives G(ready X))(chart:derives G(graph X Z))(size:s 0=room(obs X))
 (argT:derives G(ty(obs X)(w 3)D(w 5)U))(arg:derives G(signed X Z(w 3)D(w 5)U(w 7)(w 6)(s 12)))
 (bodyT:derives G(ty(obs X)(w 0)(w 1)(w 12)T))(bodyN:derives G(nf(obs X)(w 0)(w 12)))
 (body:derives G(signed X Z(w 0)(w 1)(w 12)T Zero(w 13)(s 33)))(select:derives G(sel(obs X)(selections X)(w 0)(w 4)(w 12)(w 13)(w 7)))
 (use:forall J f P,mv G J f->report J(ren f X)(rn f Z)P(rr f w)(rr f(pass(keep p s o)a))(rn f D)(rn f U)(rn f T)(rn f(s 36))(rn f mark)(rn f(s 9))(rn f(s 12))(rn f(s 33))(rn f(s 32))(rn f out)(rename_formula f result)):derives G result.
Proof.
 pose(I:=prepare G X Z p s o extra B mark out C D U T a S M chart size argT arg bodyT bodyN body select).
 eapply(ArithmeticDevelopedIndexedResources.allocate G X p s o extra B mark out C Z Zero D U result S M size argT).
 intros J f P m paid;pose proof(m _ I)as src;rewrite ArithmeticFusedSelectedIndexedInitialize.origin_ren in src.
 eapply ArithmeticFusedSelectedIndexedLaunch.start;[exact src|exact paid|exact(use J f P m)].
Qed.
End ArithmeticFusedSelectedIndexedPacket.
Print Assumptions ArithmeticFusedSelectedIndexedPacket.at_packet.
