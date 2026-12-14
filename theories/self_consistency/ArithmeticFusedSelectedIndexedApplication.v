(** Both physical children at an original application keep their
    individual typed-copy witnesses. The original operand and result
    prices agree with the actual rank and header on the copied term. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticFactTransport ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticRankedLookupInterfaces ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroHead
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampViews ArithmeticSelectedLambdaComparison
 ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedTable
 ArithmeticFusedSelectedIndexedOffer ArithmeticFusedSelectedOperandLookup ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticOccurrenceCopyDescent ArithmeticOriginalApplicationOccurrences ArithmeticUniformRankedNodes ArithmeticUniformStampObservers.
Module ArithmeticFusedSelectedIndexedApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation key:=(ArithmeticFusedOccurrenceCopyRequests.key(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive)true).
Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation booked:=ArithmeticFusedSelectedIndexedTable.book.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation stored:=ArithmeticFusedSelectedIndexedActivation.entry. Local Abbreviation chart:=ArithmeticFusedSelectedIndexedActivation.book.
Local Abbreviation res:=ArithmeticFusedSelectedIndexedPath.resources. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation table:=ArithmeticFusedSelectedPathSite.offset_table.
Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation pi:=(binary TPi).
Local Abbreviation origin:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation nx:=ArithmeticFusedSelectedIndexedActivation.contents. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Definition combined A X w p(n fn l x r i j:term):=And(And(stored A(cap X w)n fn l)(stored A(cap X w)n x r))(key p n fn l i j).
Theorem at_node G X Z P w p B A N E b c n u f x T o fn arg fl rl j d fg fh i h d0 h0
 (M:derives G(ready X))(P0:derives G(models p))(F:derives G(funded X P w))(C:derives G(cm(box w)))(path:derives G(res X w))
 (book:derives G(booked X Z P w(p 29)))(lim:p 30=cap X w)(aux:derives G(chart X Z P w A))(offset:derives G(model(table(pars p)P B)))
 (previous:derives G(rank(pars p)d0(w 3)(w 5)(w 6)(w 7)h0))(old:derives G(origin X N E f x T o))
 (H:derives G(occ X P w N E b c n u(app f x)(stamp(o 5)(o 10)(o 12))(app fn arg)(stamp j fl rl)))
 (L:derives G(row X Z N E f(pi(o 0)(o 1))(o 10)))(R:derives G(row X Z N E x(o 0)(o 12)))
 (operator:derives G(rank(pars p)d n fn fl fg fh))(operand:derives G(rank(pars p)d n arg rl i h))
 (selected:derives G(Imp(picked(box w)c f)(key p(w 3)(w 5)(w 6)(o 3)(o 5)))):
 derives G(combined A X w p n fn fl arg rl i j).
Proof.
 pose(orow:=and_left _ _ _ old);pose(typ:=and_left _ _ _ (and_right _ _ _ orow));pose(normal:=and_left _ _ _ orow).
 pose(tyf:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ orow)));pose(tyx:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ orow)))).
 pose(mark:=and_right _ _ _ (and_right _ _ _ old));pose(mf:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mark)));pose(mx:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mark))).
 pose(ch:=ArithmeticFusedSelectedIndexedPath.application G X P w N E b c n u f x(o 5)(o 10)(o 12)fn arg fl rl j T M C path typ H).
 pose(fnpath:=and_left _ _ _ ch);pose(xpath:=and_right _ _ _ ch).
 pose(nf0:=ArithmeticFusedZeroHead.first G(obs X)ArithmeticBinaryConstructors.AppNode N f x(and_left _ _ _ M)normal).
 pose(nx0:=ArithmeticFusedZeroHead.second G(obs X)ArithmeticBinaryConstructors.AppNode N f x(and_left _ _ _ M)normal).
 apply and_intro;[apply and_intro|].
 - eapply(ArithmeticFusedSelectedIndexedActivation.put G X Z P w A N E b c n u f(o 10)fn fl(pi(o 0)(o 1))(o 9)(o 11)aux).
   apply and_intro;[exact fnpath|apply and_intro;[exact L|apply and_intro;[exact tyf|apply and_intro;[exact nf0|eapply and_left;eapply and_right;eapply and_left;exact mf]]]].
 - eapply(ArithmeticFusedSelectedIndexedActivation.put G X Z P w A N E b c n u x(o 12)arg rl(o 0)(o 3)(o 13)aux).
   apply and_intro;[exact xpath|apply and_intro;[exact R|apply and_intro;[exact tyx|apply and_intro;[exact nx0|eapply and_left;eapply and_right;eapply and_left;exact mx]]]].
 - pose(pos:=and_right _ _ _ H);pose(st:=and_right _ _ _ (and_left _ _ _ pos));pose(rep:=ArithmeticFusedSelectedPathSite.ranked G X P w(pars p)N E b n u(app f x)T d0 h0 B F
     (and_intro _ _ _ (and_left _ _ _ (and_right _ _ _ P0))previous)st typ offset).
   pose(xpos:=and_right _ _ _ xpath);pose(sm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))).
   pose(price:=ArithmeticFusedSymbolicGuardedCopyGrade.copy G(src X)Zero N x(o 12)(o 3)(o 13)(table(pars p)P B)d0 n u(w 6)(w 7)h0(pars p)d n arg rl i h(box w)c
    (ArithmeticSelectedStampStorage.size(obs X))(selections X)(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))N
    (and_left _ _ _ (and_right _ _ _ M))(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ mx)))offset rep(and_left _ _ _ (and_right _ _ _ P0))operand C
    (and_right _ _ _ (and_right _ _ _ xpos))(ArithmeticHereditaryNormalSetup.original_model _ _ (and_left _ _ _ M))sm(and_left _ _ _ (and_right _ _ _ xpos))).
   pose(children:=ArithmeticOccurrenceCopyDescent.application G(box w)c u(w 6)f x(o 10)(o 12)(o 5)fn arg fl rl j C(and_right _ _ _ (and_right _ _ _ pos))).
   eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply eq_reflexivity|apply eq_reflexivity|exact price|eapply and_left;exact children|].
   exact(ArithmeticFusedSelectedIndexedOffer.at_site G X Z P w p N E b c n u f x T o fn fl d fg fh d0 h0 M F C P0 book lim old L fnpath operator previous selected).
Qed.
End ArithmeticFusedSelectedIndexedApplication.
Print Assumptions ArithmeticFusedSelectedIndexedApplication.at_node.
