(** Initialize the complete tree of the first physical substitution.
    Keep the source packet independent of the five freshly chosen tables;
    only the original rank observer and the actual marks occur in it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticRankStampWitness ArithmeticRankStampShiftFrame
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable
 ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedSupply
 ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedIndexedOperand ArithmeticFusedSelectedIndexedGood ArithmeticFusedSelectedIndexedTable ArithmeticFusedSelectedTypedMarkQuery
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedSelectedOperandLookup ArithmeticOccurrenceCopyDescent
 ArithmeticSelectedStampProgram ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedInitialize.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation room:=ArithmeticRankStampWitness.carrier. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)).
Local Abbreviation supplies:=ArithmeticFusedSelectedIndexedSupply.tables. Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer.
Local Abbreviation prices:=ArithmeticFusedSelectedIndexedBasis.prices. Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded.
Definition origin X Z(w p:fs)D U T y m d oh th g h:=And(ready X)(And(graph X Z)(And(models p)(And(Le(room(obs X))(p 1))
 (And(ty(obs X)(w 3)D(w 5)U)(And(signed X Z(w 3)D(w 5)U(w 7)(w 6)oh)(And(ty(obs X)(w 0)(w 1)(w 12)T)
 (And(nf(obs X)(w 0)(w 12))(And(signed X Z(w 0)(w 1)(w 12)T Zero(w 13)th)(And(sel(obs X)(selections X)(w 0)(w 4)(w 12)(w 13)(w 7))
 (And(cm(box w))(And(cp(box w)(w 4)(w 5)(w 6)(w 12)(w 13)y m)(ent(pars p)d(w 3)y m g h)))))))))))).
Lemma origin_ren X Z w p D U T y m d oh th g h f:rename_formula f(origin X Z w p D U T y m d oh th g h)=
 origin(ren f X)(rn f Z)(rr f w)(rr f p)(rn f D)(rn f U)(rn f T)(rn f y)(rn f m)(rn f d)(rn f oh)(rn f th)(rn f g)(rn f h).
Proof. unfold origin,sel;cbn[rename_formula];rewrite ArithmeticSelectedStampLeaves.ready_ren,ArithmeticFusedSelectedTypedMarkTable.model_ren,ArithmeticUniformStampObservers.models_ren,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticFusedSelectedTypedMarkWitness.signed_ren,ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticSelectedStampProgram.selected_rename,
 ArithmeticOccurrenceCopyDescent.models_ren,ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren;reflexivity. Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H)in get t].
Theorem assembled G X Z P w p Q U A B D V T y mark d oh th g h (o:=observer p Q U(cap X w))
 (I:derives G(origin X Z w p D V T y mark d oh th g h))(F:derives G(fund X P w))
 (Y:derives G(ArithmeticFusedSelectedPath.model(ArithmeticFusedSelectedPath.capacity(width X w))(w 14)))
 (M:derives G(supplies X Z P w p Q U A B))(ask:prices G X P w o):derives G(good o(w 3)y mark).
Proof.
 pose(mx:=and_left _ _ _ I);pose(sz:=and_left _ _ _ (and_right _ _ _ I));pose(mp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ I))).
 assert(ot:derives G(ty(obs X)(w 3)D(w 5)V))by(get I).
 assert(os:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))by(get I).
 pose(operand:=ArithmeticFusedSelectedIndexedOperand.before G X Z w o D V oh mx sz mp (and_left _ _ _ (and_right _ _ _ M))eq_refl ltac:(get I)ot(and_left _ _ _ os)(and_right _ _ _ os)).
 assert(typed:derives G(ty(obs X)(w 0)(w 1)(w 12)T))by(get I).
 pose(pos:=ArithmeticFusedSelectedIndexedPosition.start G X P w(w 12)T(w 13)y mark mx F typed ltac:(get I)ltac:(get I)).
 pose(path:=ArithmeticFusedSelectedIndexedPath.initialize _ _ _ _ _ _ _ pos typed Y).
 assert(basis:ArithmeticFusedSelectedIndexedBasis.basis G X Z P w o A B oh T).
 { constructor;first[exact mx|exact sz|exact mp|exact F|exact(and_left _ _ _ path)|exact(and_left _ _ _ M)|reflexivity|
     exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M)))|
     exact(and_left _ _ _ operand)|exact(and_right _ _ _ operand)|exact typed|exact ask|get I]. }
 eapply(ArithmeticFusedSelectedIndexedGood.at_root G X Z P w o A B oh T y mark d g h Zero th basis);get I.
Qed.
End ArithmeticFusedSelectedIndexedInitialize.
Print Assumptions ArithmeticFusedSelectedIndexedInitialize.assembled.
