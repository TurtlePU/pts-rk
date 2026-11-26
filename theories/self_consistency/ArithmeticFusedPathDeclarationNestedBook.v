(** Read a genuine indexed price request whose authenticated original
    term is a lambda. Its prices still apply to its actual physical copy
    in an independent rank checker. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases ArithmeticUniformRankedNodes
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness
 ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyInterface
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedPathDeclarationNestedFunding ArithmeticFusedPathDeclarationNestedReturn
 ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedPathDeclarationNestedBook.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module F:=ArithmeticFusedPathDeclarationNestedFunding.ArithmeticFusedPathDeclarationNestedFunding.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation matrix:=ArithmeticFusedSelectedIndexedQuery.matrix. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation funds:=ArithmeticFusedSelectedPathStart.funded.
Theorem material G X Z P w p v B h0 k s A t d g h (S:F.basis G X Z P w p v B h0)
 (line:derives G(matrix X Z P w k s))(eq:derives G(Eq(s 6)(lam A t)))(target:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 pose(node:=and_left _ _ _ (and_right _ _ _ line));pose(pair:=and_right _ _ _ (and_right _ _ _ line)).
 pose(term0:=ArithmeticFusedSelectedIndexedActivation.source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)node).
 exact(ArithmeticFusedPathDeclarationNestedReturn.copied G X Z P w p v B h0(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)A t(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)(s 13)(s 14)(s 15)(s 16)(s 17)d g h S term0 pair target).
Qed.
Theorem from_source G X Z P w p D V oh k s A t d g h
 (mx:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(mr:derives G(model(src X)))(ms:derives G(F.selection X))(cp:derives G(cm(box w)))
 (chart:derives G(graph X Z))(paid:derives G(funds X P w))(original:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))(mp:derives G(model(pars p)))
 (line:derives G(matrix X Z P w k s))(eq:derives G(Eq(s 6)(lam A t)))(target:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 eapply(F.from_source G X Z P w p oh _ mx mr ms chart mp paid cp(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ original))))).
 intros J f B mv basis;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose proof(mv _ line)as source0;rewrite ArithmeticFusedSelectedIndexedQuery.matrix_ren in source0.
 pose proof(mv _ eq)as shape;cbn[rename_formula]in shape;rewrite ArithmeticBinaryConstructors.binary_rename in shape.
 pose proof(mv _ target)as physical;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in physical.
 exact(material J(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f(src X))B(rn f oh)(rn f k)(rr f s)(rn f A)(rn f t)(rn f d)(rn f g)(rn f h)basis source0 shape physical).
Qed.
End ArithmeticFusedPathDeclarationNestedBook.
Print Assumptions ArithmeticFusedPathDeclarationNestedBook.from_source.
