(** The original lambda operand pays every selected query at its stored
    mark. The initializer then produces the full physical classifier
    certificate with no outstanding source-price obligations. *)
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkTable ArithmeticSelectedStampStorage
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankStampWitness ArithmeticRankedLookupInterfaces ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedPathDeclarationLambdaPrices ArithmeticFusedSelectedIndexedSupply ArithmeticFusedSelectedIndexedPacket ArithmeticFusedSelectedIndexedAccepted
 ArithmeticFusedSelectedIndexedInitialize ArithmeticFusedSelectedLive ArithmeticFusedSelectedObserver ArithmeticDevelopedIndexedResources ArithmeticFusedSelectedQuerySource
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup.
Module ArithmeticFusedSelectedIndexedLambda.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation observer:=ArithmeticFusedSelectedIndexedSupply.observer.
Local Abbreviation rec:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation lam:=(binary TLam).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation input:=ArithmeticFusedSelectedIndexedInitialize.origin. Local Abbreviation license:=ArithmeticFusedSelectedIndexedAccepted.license. Local Abbreviation accepted:=ArithmeticFusedSelectedIndexedAccepted.accepted.
Local Abbreviation room:=ArithmeticRankStampWitness.carrier. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Local Abbreviation pass:=ArithmeticFusedSelectedIndexedPacket.pass. Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation setup:=ArithmeticDevelopedIndexedResources.fields.
Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet.
Definition source X(w:fs)D(a:fs):=And(Eq(w 0)(Succ(w 3)))(And(rec(obs X)(w 3)(w 4)(w 1)D(a 0)(a 2)(a 3))
 (And(Eq(w 5)(lam(a 0)(a 1)))(And(grades(obs X)(w 3)D(a 0)(a 2)(a 4)(a 5)(a 6)(a 7))(reading(src X)(w 3)(w 5)(w 6)(a 5)(a 7))))).
Lemma source_ren X w D a f:rename_formula f(source X w D a)=source(ren f X)(rr f w)(rn f D)(rr f a).
Proof. unfold source;cbn[rename_formula];rewrite ArithmeticFusedPathDeclarationProductReceipt.receipt_ren,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren;reflexivity. Qed.
Lemma source_ext X (w q:fs) D a (e:forall j,j<>14->w j=q j):source X w D a=source X q D a.
Proof. unfold source;repeat rewrite e by discriminate;reflexivity. Qed.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H)in get z].
Definition declaration G X w D a(M:derives G(ready X))(S:derives G(source X w D a)):derives G(ArithmeticFusedPathDeclarationVariableLaw.law X w).
Proof. eapply(ArithmeticFusedPathDeclarationVariableLaw.lambda G X w D(a 0)(a 2)(a 3)(a 4)(a 5)(a 6)(a 7));first[exact M|get S]. Qed.
Theorem prices G X Z P w D V T y mark d oh th g h a (S:derives G(source X w D a)):
 license G X Z P w D V T y mark d oh th g h.
Proof.
 intros K f v b Q U m eq;cbn zeta;intros books I.
 pose proof(m _ S)as sr;rewrite source_ren in sr;rewrite(source_ext (ren f X)(rr f w)v(rn f D)(rr f a)(fun j hj=>eq_sym(eq j hj)))in sr.
 pose(Y:=ren f X);pose(p:=observer b Q U(cap Y v)).
 eapply(ArithmeticFusedPathDeclarationLambdaPrices.prices K Y(rp f P)v p(rn f D)(rn f V)(rn f(a 0))(rn f(a 1))(rn f(a 2))(rn f(a 3))(rn f(a 4))(rn f(a 5))(rn f(a 6))(rn f(a 7))(rn f oh)).
 all:first[get I|get sr|eapply and_left;get I].
Qed.
Theorem at_packet G X Z p s o extra B mark out C D U T a args result (S:packet G p s o extra B mark out)(w:=setup s C Z B Zero)
 (M:derives G(ready X))(chart:derives G(graph X Z))(size:s 0=room(obs X))
 (argT:derives G(ty(obs X)(w 3)D(w 5)U))(arg:derives G(signed X Z(w 3)D(w 5)U(w 7)(w 6)(s 12)))
 (bodyT:derives G(ty(obs X)(w 0)(w 1)(w 12)T))(bodyN:derives G(nf(obs X)(w 0)(w 12)))
 (body:derives G(signed X Z(w 0)(w 1)(w 12)T Zero(w 13)(s 33)))(select:derives G(sel(obs X)(selections X)(w 0)(w 4)(w 12)(w 13)(w 7)))
 (funding:derives G(source X w D args))
 (use:forall J f P,mv G J f->accepted J(ren f X)(rn f Z)P(rr f w)(rr f(pass(keep p s o)a))(rn f D)(rn f U)(rn f T)(rn f(s 36))(rn f mark)(rn f(s 9))(rn f(s 12))(rn f(s 33))(rn f(s 32))(rn f out)(rename_formula f result)):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedIndexedPacket.at_packet G X Z p s o extra B mark out C D U T a result S M chart size argT arg bodyT bodyN body select).
 intros J f P later;pose proof(later _ funding)as funds;rewrite source_ren in funds.
 eapply ArithmeticFusedSelectedIndexedAccepted.pay;[eapply declaration;[pose proof(later _ M)as ready0;rewrite ArithmeticSelectedStampLeaves.ready_ren in ready0;exact ready0|exact funds]|eapply prices;exact funds|exact(use J f P later)].
Qed.
End ArithmeticFusedSelectedIndexedLambda.
Print Assumptions ArithmeticFusedSelectedIndexedLambda.at_packet.
