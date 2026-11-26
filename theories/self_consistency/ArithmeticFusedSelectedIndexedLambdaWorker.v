(** The physically selected lambda case, directly at the two signed
    inputs of the captured substitution and at its recorded worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedPathDeclarationProductReceipt
 ArithmeticFusedSelectedIndexedWorker ArithmeticFusedSelectedIndexedLambda ArithmeticFusedSelectedIndexedAccepted ArithmeticFusedSelectedObserver ArithmeticDevelopedIndexedResources
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedIndexedLambdaWorker.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation source:=ArithmeticFusedSelectedIndexedLambda.source. Local Abbreviation actual:=ArithmeticFusedSelectedIndexedWorker.actual. Local Abbreviation slots:=ArithmeticFusedSelectedIndexedWorker.slots.
Local Abbreviation client:=ArithmeticFusedSelectedIndexedWorker.client. Local Abbreviation accepted:=ArithmeticFusedSelectedIndexedAccepted.accepted.
Local Abbreviation setup:=ArithmeticDevelopedIndexedResources.fields. Local Abbreviation packet:=ArithmeticFusedSelectedObserver.packet.
Local Abbreviation rec:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation lam:=(binary TLam).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading.
Definition original(r:fs)(j:nat):=nth j[Succ(r 0);r 2;Zero;r 0;r 1;r 6;r 10]Zero.
Definition payment A t B g ca i cb j(z:nat):=nth z[A;t;B;g;ca;i;cb;j]Zero.
Definition quote G X r A t B g ca i cb j (R:derives G(rec(obs X)(r 0)(r 1)(r 2)(r 3)A B g))(L:derives G(Eq(r 6)(lam A t)))
 (P:derives G(grades(obs X)(r 0)(r 3)A B ca i cb j))(I:derives G(reading(src X)(r 0)(r 6)(r 10)i j)):
 derives G(source X(original r)(r 3)(payment A t B g ca i cb j)).
Proof. apply and_intro;[apply eq_reflexivity|apply and_intro;[exact R|apply and_intro;[exact L|apply and_intro;assumption]]]. Defined.
Theorem at_worker G X Z r d y W R I M J f s o p B mark out extra a cash result
 (S:derives G(actual X Z r))(price:derives G(source X(original r)(r 3)cash))(later:mv G J f)
 (E:forall j,s j=rn f(slots X r d y W R I M j))(F:packet J p s o extra B mark out)
 (use:client accepted J X Z r f s o p B mark out a result):derives J result.
Proof.
 pose(Y:=ren f X);pose(z:=rn f Z);pose(v:=setup s(rn f(r 2))z B Zero).
 assert(funding:derives J(source Y v(rn f(r 3))(rr f cash))).
 { pose proof(later _ price)as old;rewrite ArithmeticFusedSelectedIndexedLambda.source_ren in old.
   change(derives J(And(Eq(s 29)(Succ(s 26)))(And(rec(obs Y)(s 26)(s 34)(rn f(r 2))(rn f(r 3))(rn f(cash 0))(rn f(cash 2))(rn f(cash 3)))
   (And(Eq(s 17)(lam(rn f(cash 0))(rn f(cash 1))))(And(grades(obs Y)(s 26)(rn f(r 3))(rn f(cash 0))(rn f(cash 2))(rn f(cash 4))(rn f(cash 5))(rn f(cash 6))(rn f(cash 7)))
   (reading(src Y)(s 26)(s 17)(s 11)(rn f(cash 5))(rn f(cash 7)))))))).
   rewrite(E 29),(E 26),(E 34),(E 17),(E 11);exact old. }
 eapply(ArithmeticFusedSelectedIndexedWorker.at_worker G X Z r d y W R I M J f s o p B mark out extra a result S later E F).
 intros K k P more;pose proof(more _ funding)as shifted;rewrite ArithmeticFusedSelectedIndexedLambda.source_ren in shifted.
 eapply ArithmeticFusedSelectedIndexedAccepted.pay;[eapply ArithmeticFusedSelectedIndexedLambda.declaration;[|exact shifted]|eapply ArithmeticFusedSelectedIndexedLambda.prices;exact shifted|exact(use K k P more)].
 pose proof(more _ (later _ (and_left _ _ _ S)))as ready0;rewrite !ArithmeticSelectedStampLeaves.ready_ren in ready0;exact ready0.
Qed.
End ArithmeticFusedSelectedIndexedLambdaWorker.
Print Assumptions ArithmeticFusedSelectedIndexedLambdaWorker.at_worker.
