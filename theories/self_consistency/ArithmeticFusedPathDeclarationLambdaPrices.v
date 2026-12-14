(** A preselected physical lambda answers the whole indexed source
    policy with the reading on the same mark used to make the copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedPathDeclarationSelectedQuery ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedQuerySource
 ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyInterface ArithmeticSelectedLambdaComparison ArithmeticRankedLookupInterfaces ArithmeticUniformStampObservers
 ArithmeticRankStampWitness ArithmeticOriginalApplicationOccurrences ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup ArithmeticBinaryConstructors.
Module ArithmeticFusedPathDeclarationLambdaPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation lam:=(binary TLam).
Local Abbreviation recipe:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation mods:=ArithmeticUniformStampObservers.models.
Local Abbreviation grade:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation reading:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Ltac take m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Theorem prices G X P w p D V A t B g ca i cb j hf
 (mx:derives G(ready X))(cb0:derives G(cm(box w)))(mp:derives G(mods p))(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(p 1)))
 (start:derives G(Eq(w 0)(Succ(w 3))))(root:derives G(recipe(obs X)(w 3)(w 4)(w 1)D A B g))(typed:derives G(ty(obs X)(w 3)D(w 5)V))
 (mark:derives G(payload X(w 3)D(w 5)(w 7)(w 6)hf))(literal:derives G(Eq(w 5)(lam A t)))
 (paid:derives G(grade(obs X)(w 3)D A B ca i cb j))(physical:derives G(reading(src X)(w 3)(w 5)(w 6)i j)):
 ArithmeticFusedSelectedIndexedBasis.prices G X P w p.
Proof.
 intros K f N E b c n x fn arg T o m origin anchor chosen.
 pose proof(m _ literal)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.lambda K(ren f X)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)(act f w)(act f p)N E b c n x fn arg T o(rn f D)(rn f V)(rn f A)(rn f t)(rn f B)(rn f g)(rn f ca)(rn f i)(rn f cb)(rn f j)(rn f hf));
 first[exact(m _ start)|exact(m _ room)|exact origin|exact anchor|exact chosen|exact shape|take m mx ArithmeticSelectedStampLeaves.ready_ren|
 take m root ArithmeticFusedPathDeclarationProductReceipt.receipt_ren|take m cb0 ArithmeticOccurrenceCopyDescent.models_ren|take m mp ArithmeticUniformStampObservers.models_ren|
 take m typed ArithmeticTypedEnvironmentSyntax.typing_rename|take m mark ArithmeticSelectedStampWitness.payload_ren|take m paid ArithmeticRankedLookupInterfaces.grades_ren|
 take m physical ArithmeticFusedOccurrenceCopyInterface.reading_ren].
Qed.
End ArithmeticFusedPathDeclarationLambdaPrices.
Print Assumptions ArithmeticFusedPathDeclarationLambdaPrices.prices.
