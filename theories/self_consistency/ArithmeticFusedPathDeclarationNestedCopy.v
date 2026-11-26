(** Compare a physical descendant of the first substitution with its
    authenticated original rank row. At a lambda both component prices
    survive even when its newly copied body contains a redex. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticRankedOffsetSupply ArithmeticRankStampShiftSupply ArithmeticOffsetGradeRecovery ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticRankStampNodes ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticOccurrenceBinderAction ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticRankStampWitness ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyBinderParts ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedStampStorage ArithmeticSelectedLambdaComparison ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPath ArithmeticFusedPathDeclarationNestedFunding ArithmeticFusedSymbolicGuardedCopyGrade
 ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticFusedOccurrenceCopyShiftReconstruction.
Module ArithmeticFusedPathDeclarationNestedCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation table:=ArithmeticFusedSelectedPathSite.offset_table.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation sort0:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation state:=ArithmeticFusedPathDeclarationNestedFunding.basis. Local Abbreviation paths:=ArithmeticFusedSelectedIndexedPath.resources.
Definition grade G X P w p op B N E b c n x t l u m T fc g flag d v h d0 h0
 (M:derives G(ready X))(F:derives G(funded X P w))(C:derives G(cm(box w)))(dst:derives G(model(pars p)))(opm:derives G(model op))
 (off:derives G(model(table op P B)))(previous:derives G(rank op d0(w 3)(w 5)(w 6)(w 7)h0))
 (site:derives G(occ X P w N E b c n x t l u m))(typed:derives G(ty(obs X)N E t T))
 (source:derives G(rank(src X)fc N t l g flag))(dest:derives G(rank(pars p)d n u m v h)):derives G(Eq g v).
Proof.
 pose(pos:=and_right _ _ _ site). pose(st:=and_right _ _ _ (and_left _ _ _ pos)).
 pose(rep:=ArithmeticFusedSelectedPathSite.ranked G X P w op N E b n x t T d0 h0 B F(and_intro _ _ _ opm previous)st typed off).
 eapply(ArithmeticFusedSymbolicGuardedCopyGrade.copy G(src X)fc N t l g flag(table op P B)d0 n x(w 6)(w 7)h0(pars p)d n u m v h(box w)c
 (ArithmeticSelectedStampStorage.size(obs X))(selections X)(syntax_bound(obs X))(syntax_table(obs X))N).
 exact(and_left _ _ _ (and_right _ _ _ M)). exact source. exact off. exact rep. exact dst. exact dest. exact C.
 exact(and_right _ _ _ (and_right _ _ _ pos)). exact(original_model _ _ (and_left _ _ _ M)).
 exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M)))). exact(and_left _ _ _ (and_right _ _ _ pos)).
Qed.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation cp:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation rw:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation rt:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation raised:=ArithmeticOccurrenceBinderAction.raised.
Definition after_lift G X Z P w p op B h0 n x y N t r j cap hf d v bl bg fh c
 (S:state G X Z P w p op B h0)
 (rep:derives G(rank(table op P B)Zero n x(w 6)(w 7)h0))
 (scope:derives G(fact(rt P)(Succ(rw P))Scope[n;x]))(lift:derives G(raised(box w)x y))
 (old:derives G(rank(src X)cap N t r j hf))(target:derives G(rank(pars p)d(Succ n)v bl bg fh))
 (move:derives G(cp(box w)c y(w 6)t r v bl))(guard:derives G(sel(obs X)(selections X)N c t r(w 7))):
 derives G(Eq j bg).
Proof.
 pose proof S as saved;destruct S as [mx sr sm graph dst funds cm0 opm off prev].
 pose(T:=table op P B);pose(cb:=box w).
 eapply(ArithmeticRankStampShiftSupply.fresh G(T 0)(T 1)(T 2)(T 3)(rw P)(rt P)(cb 0)(cb 1)Zero n x(w 6)(w 7)h0 Zero y _
 off rep(ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ (and_left _ _ _ funds))(and_left _ _ _ cm0)(zero _ _)scope lift).
 intros K f A R U m raw rank0 ns current.
 pose(H:=ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f m saved);destruct H as [my sr0 sm0 gr dst0 pay cp0 op0 off0 prev0].
 pose proof(m _ old)as ro;unfold rank in ro;rewrite ArithmeticRankedRedexProgram.fact_rename in ro.
 pose proof(m _ target)as target0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in target0.
 pose proof(m _ move)as moved;rewrite ArithmeticOccurrenceCopyDescent.move_ren in moved.
 pose proof(m _ guard)as marked;unfold sel in marked;rewrite ArithmeticSelectedStampProgram.selected_rename in marked.
 pose(Y:=ren f X);pose(ww:=rr f w);pose(v2:=ArithmeticOffsetGradeRecovery.table(ArithmeticRankStampShiftSupply.size(rn f(T 0))A)U R(Succ A)).
 eapply(ArithmeticFusedSymbolicGuardedCopyGrade.copy K(src Y)(rn f cap)(rn f N)(rn f t)(rn f r)(rn f j)(rn f hf)v2 Zero(Succ(rn f n))(rn f y)(ww 6)(ww 7)(rn f h0)
 (pars(rr f p))(rn f d)(Succ(rn f n))(rn f v)(rn f bl)(rn f bg)(rn f fh)(box ww)(rn f c)
 (ArithmeticSelectedStampStorage.size(obs Y))(selections Y)(syntax_bound(obs Y))(syntax_table(obs Y))(rn f N)).
 exact sr0. exact ro. exact rank0. exact current. exact dst0. exact target0. exact cp0. exact moved. exact(original_model _ _ my). exact sm0. exact marked.
Qed.
Theorem at_fields G X Z P w p op B h0 N E b c n x D t U v l r al bl g dom z o T cap j hf d bg fh
 (S:state G X Z P w p op B h0)(typed:derives G(ty(obs X)N E(lam D t)T))
 (old:derives G(rank(src X)cap(Succ N)t r j hf))(target:derives G(rank(pars p)d(Succ n)v bl bg fh))
 (loc:derives G(occ X P w N E b c n x(lam D t)(bind g dom l r)(lam U v)(bind z o al bl))):
 derives G(And(Eq dom o)(Eq j bg)).
Proof.
 pose proof S as saved;destruct S as [mx sr sm graph dst funds cop opm off prev].
 pose(pos:=and_right _ _ _ loc);pose(st:=and_right _ _ _ (and_left _ _ _ pos));pose(cp0:=and_right _ _ _ (and_right _ _ _ pos)).
 pose(stamp:=ArithmeticFusedOccurrenceCopyBinderParts.stamps G(box w)c(w 6)D t l r g dom true z o al bl cop(and_right _ _ _ cp0)).
 apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ stamp))|].
 pose(child:=and_right _ _ _ (ArithmeticSelectedStampViews.binder G(ArithmeticSelectedStampStorage.size(obs X))(selections X)(syntax_bound(obs X))(syntax_table(obs X))
 N c D t l r g dom(w 7)true sm(and_left _ _ _ (and_right _ _ _ pos)))).
 assert(amount:derives G(Le b(ArithmeticOffsetSubstitutionSetup.source_bound P))).
 {eapply transitive;[|exact(and_left _ _ _ (and_right _ _ _ funds))];eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)].
 eapply right_equality;[apply symmetry;exact(and_left _ _ _ st)|apply ArithmeticDigitBounds.extend_left]. }
 pose(both:=ArithmeticRankedOffsetSupply.term G P(op 0)(op 1)(op 2)(op 3)B Zero(w 3)(w 5)(w 6)(w 7)h0 Zero b x(and_left _ _ _ funds)opm prev off amount(zero _ _)
 (and_right _ _ _ (and_right _ _ _ funds))(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))).
 pose(dep:=symmetry _ _ _ (and_left _ _ _ (and_right _ _ _ st))).
 assert(scope:derives G(fact(rt P)(Succ(rw P))Scope[n;x])) by(eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ both)];repeat first[split|exact tt|apply eq_reflexivity|exact dep]).
 assert(rep:derives G(rank(table op P B)Zero n x(w 6)(w 7)h0)) by(eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ both)];repeat first[split|exact tt|apply eq_reflexivity|exact dep]).
 eapply(ArithmeticFusedOccurrenceCopyBinderParts.children G(box w)c x(w 6)D t l r g dom true U v z o al bl _ cop cp0).
 intros K f y m images;pose(Y:=ren f X);pose(ww:=rr f w);pose(q:=rr f p);pose(Pf:=rp f P).
 pose(H:=ArithmeticFusedPathDeclarationNestedFunding.lift _ _ _ _ _ _ _ _ _ K f m saved).
 pose proof(m _ scope)as scope0;rewrite ArithmeticCheckerFacts.fact_rename in scope0.
 pose proof(m _ rep)as ranked;unfold rank,table,ArithmeticOffsetGradeRecovery.table in ranked;rewrite ArithmeticRankedRedexProgram.fact_rename,ArithmeticRankStampShiftSupply.size_rename in ranked.
 pose proof(m _ old)as ro;unfold rank in ro;rewrite ArithmeticRankedRedexProgram.fact_rename in ro.
 pose proof(m _ target)as target0;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in target0.
 pose proof(m _ child)as guarded;rewrite ArithmeticSelectedStampProgram.selected_rename in guarded.
 exact(after_lift K Y(rn f Z)Pf ww q(rr f op)(rn f B)(rn f h0)(rn f n)(rn f x)y(Succ(rn f N))(rn f t)(rn f r)(rn f j)(rn f cap)(rn f hf)(rn f d)(rn f v)(rn f bl)(rn f bg)(rn f fh)(Succ(rn f c))
 H ranked scope0(and_left _ _ _ images)ro target0(and_right _ _ _ (and_right _ _ _ images))guarded).
Qed.
End ArithmeticFusedPathDeclarationNestedCopy.
Print Assumptions ArithmeticFusedPathDeclarationNestedCopy.at_fields.
