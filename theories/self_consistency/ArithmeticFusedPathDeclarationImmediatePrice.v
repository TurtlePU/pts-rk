(** Every indexed copied query whose actual term is a lambda already
    has its requested two grades. Raw substitution identifies its two
    possible origins at this very occurrence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedQuerySource
 ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedPathDeclarationVariableCopy ArithmeticFusedPathDeclarationNestedFunding ArithmeticFusedPathDeclarationNestedBook
 ArithmeticFusedPathDeclarationNestedReturn ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticOccurrenceCopyDescent ArithmeticHereditaryNormalSetup ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOffsetSubstitutionSetup
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationImmediatePrice.
Import ListNotations ArithmeticCheckerProgram.ArithmeticCheckerProgram StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Module F:=ArithmeticFusedPathDeclarationNestedFunding.ArithmeticFusedPathDeclarationNestedFunding.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation matrix:=ArithmeticFusedSelectedIndexedQuery.matrix. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation lam:=(binary TLam). Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation law:=ArithmeticFusedPathDeclarationVariableLaw.law.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation graph:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation funds:=ArithmeticFusedSelectedPathStart.funded.
Local Ltac take m h law0:=let e:=fresh in pose proof(m _ h)as e;rewrite law0 in e;exact e.
Definition retained G X Z P w p v B oh k s d g h(S:F.basis G X Z P w p v B oh)
 (line:derives G(matrix X Z P w k s))(old:derives G(shape true(s 6)))(target:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact old];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
 pose(f:=fun j=>2+j);match goal with |-derives (?head::_) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(s 6)head)end.
 eapply(ArithmeticFusedPathDeclarationNestedBook.material _ (ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f v)(rn f B)(rn f oh)(rn f k)(rr f s)(Var 1)(Var 0)(rn f d)(rn f g)(rn f h)(F.lift _ _ _ _ _ _ _ _ _ _ _ m S));
 [take m line ArithmeticFusedSelectedIndexedQuery.matrix_ren|apply here|take m target ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren].
Qed.
Theorem at_matrix G X Z P w p D V oh k s A t d g h
 (mx:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(mr:derives G(model(src X)))(ms:derives G(F.selection X))(cp:derives G(cm(box w)))
 (chart:derives G(graph X Z))(fund:derives G(funds X P w))(original:derives G(signed X Z(w 3)D(w 5)V(w 7)(w 6)oh))(mp:derives G(model(pars p)))(paid:derives G(law X w))
 (line:derives G(matrix X Z P w k s))(literal:derives G(Eq(s 8)(lam A t)))(target:derives G(rank(pars p)d(s 4)(s 8)(s 9)g h)):
 derives G(read0(pars p)(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 pose(old:=and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ original)))).
 pose(site:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ line)));pose(pos:=and_right _ _ _ site);pose(action:=and_right _ _ _ (and_right _ _ _ pos)).
 eapply or_elim;[exact(ArithmeticFusedOccurrenceCopyChoice.at_binary G true(box w)(s 3)(s 5)(w 6)(s 6)(s 7)(s 8)(s 9)A t cp action literal)| |].
 - match goal with |-derives (?head::_) _=>pose(J:=head::G)end.
   eapply(F.from_source J X Z P w p oh _ (under _ _ _ mx)(under _ _ _ mr)(under _ _ _ ms)(under _ _ _ chart)(under _ _ _ mp)(under _ _ _ fund)(under _ _ _ cp)(under _ _ _ old)).
   intros K f B more S;rewrite ArithmeticFusedPathDeclarationNestedReturn.read_ren.
   eapply(retained K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f(src X))B(rn f oh)(rn f k)(rr f s)(rn f d)(rn f g)(rn f h)S);
   [take more (under G (shape true(s 6)) _ line) ArithmeticFusedSelectedIndexedQuery.matrix_ren|take more (here G (shape true(s 6))) ArithmeticFusedOccurrenceCopyHead.shape_ren|
    take more (under G (shape true(s 6)) _ target) ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren].
 - eapply(ArithmeticFusedPathDeclarationVariableCopy.at_variable _ X Z P w(pars p)k s d g h oh A t);
   first[apply under;assumption|eapply and_left;apply here].
Qed.
End ArithmeticFusedPathDeclarationImmediatePrice.
Print Assumptions ArithmeticFusedPathDeclarationImmediatePrice.at_matrix.
