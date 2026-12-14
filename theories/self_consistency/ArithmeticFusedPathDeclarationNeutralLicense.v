(** The final allocated observer can use its two real query books to
    price a neutral selected operand at every binder of the initial copy. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram ArithmeticSelectedStampWitness ArithmeticTypingOffsetParameters ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationNeutralPrices ArithmeticFusedSelectedIndexedAccepted ArithmeticFusedSelectedIndexedSupply
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedOccurrenceCopyHead ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedPathDeclarationNeutralLicense.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Ltac get h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in get r].
Theorem license G Q F T A v r p q root s D C V S R W B Z P w rootT y mark d oh th g h (X:=Settings(dst F T A)S R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V))
 (d0:w 3=s 0)(k0:w 4=s 2)(c0:w 1=s 1)(u0:w 5=s 3)(start:derives G(Eq(w 0)(Succ(w 3))))(neutral:derives G(Not(shape true(w 5)))):
 ArithmeticFusedSelectedIndexedAccepted.license G X Z P w D V rootT y mark d oh th g h.
Proof.
 intros J f ww init tab aux m coordinates;cbn zeta;intros store data.
 pose(yy:=ren f X). pose(o:=ArithmeticFusedSelectedIndexedSupply.observer init tab aux(ArithmeticFusedSelectedQuerySource.cap yy ww)).
 pose(bs:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in bs.
 pose proof(m _ hit)as point;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in point.
 eapply(ArithmeticFusedPathDeclarationNeutralPrices.prices J(rename_parameters f Q)(O.rename_parameters f F)(rn f T)(rn f A)(rn f v)(act f r)(act f p)(act f q)(act f root)(act f s)(rn f D)(rn f C)(rn f V)
 (O.rename_parameters f S)(rn f R)(rn f W)(rn f B)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P)ww o(rn f Z)(rn f oh)bs point).
 - rewrite(coordinates 3 ltac:(lia)),d0;reflexivity.
 - rewrite(coordinates 4 ltac:(lia)),k0;reflexivity.
 - rewrite(coordinates 1 ltac:(lia)),c0;reflexivity.
 - rewrite(coordinates 5 ltac:(lia)),u0;reflexivity.
 - rewrite(coordinates 0 ltac:(lia)),(coordinates 3 ltac:(lia));exact(m _ start).
 - get data.
 - get data.
 - get data.
 - get data.
 - exact store.
 - reflexivity.
 - get data.
 - rewrite(coordinates 5 ltac:(lia));pose proof(m _ neutral)as no;cbn[Not rename_formula]in no;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in no;exact no.
Qed.
End ArithmeticFusedPathDeclarationNeutralLicense.
Print Assumptions ArithmeticFusedPathDeclarationNeutralLicense.license.
