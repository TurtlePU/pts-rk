(** Recover the shifted replacement rank in a fresh observer chosen at
    the original source. The destination rank checker is independent. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticSelectedStampLeaves ArithmeticFusedSelectedTypedMarkTable ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticRankedOffsetSupply ArithmeticRankStampShiftSupply ArithmeticOffsetGradeRecovery ArithmeticUniformRankedNodes
 ArithmeticUniformStampObservers ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathSite
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedBasis ArithmeticSelectedLambdaComparison ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationNestedFunding.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation chart:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation fund:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation path:=ArithmeticFusedSelectedIndexedPath.resources. Local Abbreviation off:=ArithmeticFusedSelectedPathSite.offset_table. Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Definition selection X:=ArithmeticSelectedStampProgram.model(ArithmeticSelectedStampStorage.size(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))(Succ(ArithmeticHereditaryNormalSetup.syntax_bound(obs X)))(selections X).
Record basis G X Z P w p v B h0:=Basis {
 originals:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)); source_rank:derives G(model(src X)); selected:derives G(selection X); signed:derives G(chart X Z); physical:derives G(model(pars p)); funded:derives G(fund X P w);
 copy:derives G(cm(box w)); operand_model:derives G(model v); offsets:derives G(model(off v P B));
 previous:derives G(rank v Zero(w 3)(w 5)(w 6)(w 7)h0)
}.
Definition indexed G X Z P w p A B h0 rootT (S:ArithmeticFusedSelectedIndexedBasis.basis G X Z P w p A B h0 rootT):
 basis G X Z P w p(pars p)B h0.
Proof.
 destruct S as [mx gr phy paid cp path0 book size aux off0 prev tree root0 ask].
 constructor;first[assumption|exact(and_left _ _ _ mx)|exact(and_left _ _ _ (and_right _ _ _ mx))|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mx))))|exact(and_left _ _ _ (and_right _ _ _ phy))].
Qed.
Local Ltac liftone m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Definition lift G X Z P w p v B h0 K f(m:mv G K f)(S:basis G X Z P w p v B h0):
 basis K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f v)(rn f B)(rn f h0).
Proof.
 destruct S as [mx mr ms graph mp paid cp vo om prev];constructor.
 - liftone m mx ArithmeticHereditaryNormalSetup.conditions_rename.
 - pose proof(m _ mr)as rank0;unfold model,src in rank0|-*;rewrite ArithmeticRankedRedexProgram.model_rename in rank0;exact rank0.
 - pose proof(m _ ms)as select0;unfold selection in select0|-*;rewrite ArithmeticSelectedStampProgram.model_rename in select0;exact select0.
 - liftone m graph ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - pose proof(m _ mp)as old;unfold model in old|-*;cbn[pars]in old|-*;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in old;exact old.
 - liftone m paid ArithmeticFusedSelectedPathStart.funded_ren.
 - liftone m cp ArithmeticOccurrenceCopyDescent.models_ren.
 - exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m vo).
 - pose proof(m _ om)as old;unfold model,off,ArithmeticOffsetGradeRecovery.table in old|-*;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankStampShiftSupply.size_rename in old;exact old.
 - pose proof(m _ prev)as old;unfold rank in old|-*;rewrite ArithmeticRankedRedexProgram.fact_rename in old;exact old.
Qed.
Theorem from_source G X Z P w p h0 result
 (mx:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(mr:derives G(model(src X)))(ms:derives G(selection X))(graph:derives G(chart X Z))(mp:derives G(model(pars p)))(paid:derives G(fund X P w))
 (cp:derives G(cm(box w)))(prev:derives G(rank(src X)Zero(w 3)(w 5)(w 6)(w 7)h0))

 (go:forall K f B,mv G K f->basis K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rr f(src X))B(rn f h0)->derives K(rename_formula f result)):
 derives G result.
Proof.
 eapply(ArithmeticRankedOffsetSupply.observer G P((src X)0));intros K f B m shift;eapply(go K f B m);constructor.
 - liftone m mx ArithmeticHereditaryNormalSetup.conditions_rename.
 - pose proof(m _ mr)as rank0;unfold model,src in rank0|-*;rewrite ArithmeticRankedRedexProgram.model_rename in rank0;exact rank0.
 - pose proof(m _ ms)as select0;unfold selection in select0|-*;rewrite ArithmeticSelectedStampProgram.model_rename in select0;exact select0.
 - liftone m graph ArithmeticFusedSelectedTypedMarkTable.model_ren.
 - pose proof(m _ mp)as old;unfold model in old|-*;cbn[pars]in old|-*;rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticUniformStampObservers.rank_ren in old;exact old.
 - liftone m paid ArithmeticFusedSelectedPathStart.funded_ren.
 - liftone m cp ArithmeticOccurrenceCopyDescent.models_ren.
 - apply(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ m);exact mr.
 - exact shift.
 - pose proof(m _ prev)as old;unfold rank in old|-*;rewrite ArithmeticRankedRedexProgram.fact_rename in old;exact old.
Qed.
End ArithmeticFusedPathDeclarationNestedFunding.
Print Assumptions ArithmeticFusedPathDeclarationNestedFunding.from_source.
