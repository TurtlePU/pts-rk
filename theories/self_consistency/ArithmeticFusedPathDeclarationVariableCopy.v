(** Read both grades at the shifted selected variable itself. A new rank
    observer transports the source reading through the actual offset and
    re-registers it using the stored target rank row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticDigitBounds ArithmeticRankStampNodes
 ArithmeticSelectedStampWitness ArithmeticSelectedLambdaComparison ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedQuery
 ArithmeticFusedPathDeclarationVariableLaw ArithmeticFusedPathDeclarationSelectedQuery ArithmeticFusedSelectedOffsetReading ArithmeticFusedOccurrenceCopyShiftEndpoint
 ArithmeticFusedOccurrenceCopyInterface ArithmeticFusedOccurrenceCopyRoot ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyHead
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticRankedOffsetSupply ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedPathSite ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedOffsetPrefix ArithmeticHereditaryNormalSetup ArithmeticRankedLookupInterfaces ArithmeticOccurrenceCopyDescent
 ArithmeticArgumentPruning ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationVariableCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation var:=(unary TVar).
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation rank:=ArithmeticRankedRedexCases.entry. Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation law:=ArithmeticFusedPathDeclarationVariableLaw.law. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation choice:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation line:=ArithmeticFusedSelectedIndexedQuery.matrix.
Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Abbreviation off:=ArithmeticOffsetShiftCoherenceSetup.renamed. Local Abbreviation coh:=ArithmeticOffsetSubstitutionSetup.coherence. Local Abbreviation sn:=ArithmeticOffsetSubstitutionSetup.source_bound.
Local Abbreviation tab:=ArithmeticOffsetSubstitutionSetup.source_table. Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation mk:=ArithmeticFusedSelectedOffsetReading.table. Local Abbreviation bound:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation syntax:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation o0:=ArithmeticOffsetSubstitutionSetup.offset_bound. Local Abbreviation y0:=ArithmeticOffsetSubstitutionSetup.offset_syntax. Local Abbreviation u0:=ArithmeticOffsetSubstitutionSetup.offset_table.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Ltac parts H:=first[exact H|exact(and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H)in parts z].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law0:=let e:=fresh in pose proof(m _ h)as e;rewrite law0 in e;exact e.
Definition replay G P r p n t l i j b x d N u m g h A body
 (C:derives G(cond P))(R:derives G(model r))(M:derives G(model p))(B:derives G(Le b(sn P)))(sc:derives G(raw(tab P)(Succ(sn P))Scope[n;t]))
 (sh:derives G(off(coh P)Zero b t x))(old:derives G(read0 r n t l i j))(at0:derives G(rank p d N u m g h))
 (term0:derives G(Eq u x))(label:derives G(Eq m l))(head:derives G(Eq u(lam A body))):derives G(read0 p N u m i j).
Proof.
 eapply(ArithmeticRankedOffsetSupply.observer G P(r 0));intros J f fresh more offset;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(w:=rr f r);pose(q:=rr f p);pose(F:=rp f P);pose(wide:=mk(w 0)(bound F)(syntax F)fresh).
 pose(read:=ArithmeticFusedSelectedOffsetReading.offset J F w fresh(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)Zero(rn f b)(rn f x)
  ltac:(take more C ArithmeticOffsetSubstitutionSetup.conditions_rename)(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more R)offset(more _ B)(zero _ _)
  ltac:(take more sc ArithmeticCheckerFacts.fact_rename)ltac:(take more sh ArithmeticOffsetShiftCoherenceSetup.renamed_rename)ltac:(take more old ArithmeticFusedOccurrenceCopyInterface.reading_ren)).
 pose(eq:=more _ term0);pose(lab:=more _ label).
 pose(read1:=ArithmeticFusedOccurrenceCopyRoot.point J true wide(Add(rn f n)(rn f b))(rn f x)(rn f l)(rn f u)(rn f m)(rn f i)(rn f j)eq lab read).
 eapply(ArithmeticFusedSelectedOffsetReading.register_row J wide q _ _ _ _ _ _ _ _ _ (rn f A)(rn f body));[exact offset|exact(ArithmeticRankedOccurrenceInduction.lift_model _ _ _ _ more M)|exact read1| |].
 - pose proof(more _ at0)as typed;unfold rank in typed;rewrite ArithmeticRankedRedexProgram.fact_rename in typed;exact typed.
 - pose proof(more _ head)as lit;cbn[rename_formula]in lit;rewrite ArithmeticBinaryConstructors.binary_rename in lit;exact lit.
Qed.
Definition entries (s:fs)name j:=nth j[s 0;s 1;s 2;name;s 10;s 11;s 12;s 13;s 14;s 15]Zero.
Theorem at_variable G X Z P w p k s d g h hf A body (mx:derives G(ArithmeticHereditaryNormalSetup.conditions(obs X)))(mr:derives G(model(src X)))
 (M:derives G(model p))(F:derives G(funded X P w))(C:derives G(cm(box w)))(paid:derives G(law X w))
 (original:derives G(rank(src X)Zero(w 3)(w 5)(w 6)(w 7)hf))(query:derives G(line X Z P w k s))
 (picked:derives G(choice(box w)(s 3)(s 6)))(current:derives G(rank p d(s 4)(s 8)(s 9)g h))(head:derives G(Eq(s 8)(lam A body))):
 derives G(read0 p(s 4)(s 8)(s 9)(s 13)(s 15)).
Proof.
 pose(cash:=and_right _ _ _ query);pose(resources:=and_left _ _ _ cash);pose(site:=and_left _ _ _ resources);pose(pos:=and_right _ _ _ site).
 pose(anchor:=and_left _ _ _ pos);pose(st:=and_right _ _ _ anchor);pose(gr:=and_right _ _ _ cash).
 pose(typed:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ resources))).
 pose(sh:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st))).
 pose(pair:=ArithmeticFusedOccurrenceCopyBetaEdge.selected _ _ _ _ _ _ _ _ _ C(and_right _ _ _ (and_right _ _ _ pos))picked).
 pose(ex:=and_left _ _ _ pair);pose(lab:=and_right _ _ _ pair);pose(C0:=and_left _ _ _ F).
 pose(shModel:=ArithmeticOffsetShiftCoherenceSetup.offset_model G _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions G P C0)).
 pose(was:=ArithmeticFusedOccurrenceCopyShiftEndpoint.old_head G(src X)(o0 P)(y0 P)(u0 P)Zero(w 3)(w 5)(w 6)(w 7)hf Zero(s 2)(s 5)A body mr original shModel sh
 (transitivity _ _ _ _ (symmetry _ _ _ ex)head)).
 assert(bnd:derives G(Le(s 2)(sn P))).
 { eapply transitive;[|eapply and_left;eapply and_right;exact F];eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)];
   eapply right_equality;[apply symmetry;eapply and_left;exact st|apply ArithmeticDigitBounds.extend_left]. }
 eapply(replay G P(src X)p(w 3)(w 5)(w 6)(s 13)(s 15)(s 2)(s 5)d(s 4)(s 8)(s 9)g h A body C0 mr M bnd (and_right _ _ _ (and_right _ _ _ F))sh);[|exact current|exact ex|exact lab|exact head].
 eapply(ArithmeticFusedPathDeclarationSelectedQuery.named G(obs X)(box w)(s 0)(s 1)(s 3)(s 6)(pi(s 10)(s 11))_ mx C picked typed).
 intros J f name more lit nn;rewrite ArithmeticFusedOccurrenceCopyInterface.reading_ren.
 pose(Y:=ren f X);pose(v:=rr f w);pose(t:=rr f s).
 pose proof(more _ typed)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tt0.
 assert(ty0:derives J(typ(obs Y)(t 0)(t 1)(var name)(pi(t 10)(t 11))))by(eapply ArithmeticFactTransport.transport;[|exact tt0];eqs).
 assert(num0:derives J(num(obs Y)name(Add(v 4)(t 2))))by(eapply ArithmeticFactTransport.transport;[|exact nn];repeat first[split|exact tt|apply eq_reflexivity|exact(more _ (and_left _ _ _ anchor))]).
 eapply(ArithmeticFusedPathDeclarationVariableLaw.apply_at J Y v(entries t name));[take more paid ArithmeticFusedPathDeclarationVariableLaw.law_ren| |take more was ArithmeticFusedOccurrenceCopyHead.shape_ren].
 unfold ArithmeticFusedPathDeclarationVariableLaw.input;apply and_intro;[exact(more _ (and_left _ _ _ st))|apply and_intro;[|apply and_intro;[exact ty0|apply and_intro;[exact num0|take more gr ArithmeticRankedLookupInterfaces.grades_ren]]]].
 pose(pr:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ st)));take more pr ArithmeticTypedOffsetPrefix.state_rename.
Qed.
End ArithmeticFusedPathDeclarationVariableCopy.
Print Assumptions ArithmeticFusedPathDeclarationVariableCopy.at_variable.
