(** The physical copy of an original marked lambda may change both its
    body and body stamp. The actual lexical guard and the shifted argument
    preserve its original classifier, also when the copied body is redexful. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticRankedGradeFunctionality ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticRankStampShiftSupply ArithmeticOffsetGradeRecovery ArithmeticOffsetShiftEnvelopes ArithmeticOffsetShiftCoherenceSetup
 ArithmeticFusedSymbolicGuardedCopyGrade ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction
 ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedLambdaComparison ArithmeticLambdaGradeDecoration ArithmeticFusedOccurrenceCopySweepCode ArithmeticFusedOccurrenceCopySweepChain
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRetained.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation sh:=ArithmeticOccurrenceBinderAction.raised.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation sel p m k t l g:=(ArithmeticSelectedStampProgram.selected (p 9)(guard p)m k t l g).
Local Abbreviation scope p n x:=(ArithmeticCheckerFacts.fact (p 3)(Succ(p 1)) Scope [n;x]).
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation label:=ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition body G p orig q box d n x l g h shifted cap m t b i flag e N u a j hf k depth
 (P:derives G(models p))(O:derives G(model orig))(Q:derives G(model q))(M:derives G(cm box))
 (arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))(lift:derives G(sh box x shifted))
 (old:derives G(ent orig cap m t b i flag))(new:derives G(ent q e N u a j hf))
 (copied:derives G(move box k shifted l t b u a))(selected:derives G(sel p depth k t b g)):
 derives G(Eq i j).
Proof.
 eapply (ArithmeticRankStampShiftSupply.fresh G (rk p)(p 4)(p 3)(Succ(p 1))(p 1)(p 3)(box 0)(box 1) d n x l g h Zero shifted);
 [get P|get arg|get P|get M|apply zero|exact sc|exact lift|].
 intros K f A B Z mv rm rank0 scope0 arg0.
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ old) as oo;unfold ent in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose proof (mv _ new) as nn;unfold ent in nn;rewrite ArithmeticRankedRedexProgram.fact_rename in nn.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ copied) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
 pose proof (mv _ selected) as ss;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in ss.
 pose (F:=ren f p).
 eapply (ArithmeticFusedSymbolicGuardedCopyGrade.copy K (ren f orig)(rn f cap)(rn f m)(rn f t)(rn f b)(rn f i)(rn f flag)
 (ArithmeticOffsetGradeRecovery.table (ArithmeticRankStampShiftSupply.size (rn f(rk p)) A) Z B (Succ A))
 (rn f d)(Succ(rn f n))(rn f shifted)(rn f l)(rn f g)(rn f h)(ren f q)(rn f e)(rn f N)(rn f u)(rn f a)(rn f j)(rn f hf)
 (ren f box)(rn f k)(guard F)(F 9)(ArithmeticOffsetShiftEnvelopes.limit(F 1))(F 6)(rn f depth));
 [exact (ArithmeticRankedOccurrenceInduction.lift_model G orig K f mv O)|exact oo|exact rank0|exact arg0|
 exact (ArithmeticRankedOccurrenceInduction.lift_model G q K f mv Q)|exact nn|exact mm|exact cp|
 exact (ArithmeticOffsetShiftCoherenceSetup.original_model _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pp)))))|get pp|exact ss].
Qed.
Theorem from_entry G old_table p q box cap d n x l g h N A t cv i j al bl bh k depth m u a I J s offset
 (model0:derives G(model old_table))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (original:derives G(ent old_table cap N t bl j bh))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (action:derives G(move box k x l (lam A t)(bind cv i al bl)u a))
 (selected:derives G(sel p depth k (lam A t)(bind cv i al bl) g))
 (record:derives G(side (rk q)(q 4)m u a I J s offset)):derives G(And(Eq i I)(Eq j J)).
Proof.
 pose (child:=and_right _ _ _ (ArithmeticSelectedStampViews.binder G (guard p)(p 9)(ArithmeticOffsetShiftEnvelopes.limit(p 1))(p 6) depth k A t al bl cv i g true ltac:(get P) selected)).
 eapply (ArithmeticOccurrenceBinderAction.children G box k x l A t al bl cv i u a);[exact M|exact action|].
 intros K f B v ll rr y mv raw stamp copies.
 pose proof (mv _ record) as data;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in data.
 pose proof (mv _ P) as pp;rewrite ArithmeticUniformStampObservers.models_ren in pp.
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 pose proof (mv _ arg) as ax;rewrite ArithmeticUniformStampObservers.row_ren in ax.
 pose proof (mv _ sc) as sx;rewrite ArithmeticCheckerFacts.fact_rename in sx.
 pose proof (mv _ child) as xx;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in xx.
 pose proof (mv _ original) as oo;unfold ent in oo;rewrite ArithmeticRankedRedexProgram.fact_rename in oo.
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose (terms:=transitivity _ _ _ _ (symmetry _ _ _ raw)(and_left _ _ _ data)).
 pose (marks:=transitivity _ _ _ _ (symmetry _ _ _ stamp)(and_left _ _ _ (and_right _ _ _ data))).
 pose (dom:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.first _ _ _ _ _ marks)).
 pose (eb:=ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ terms).
 pose (el:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ marks)).
 pose (actual:=and_right _ _ _ (and_right _ _ _ copies)).
 assert (cp:derives K(move (ren f box)(Succ(rn f k))y(rn f l)(rn f t)(rn f bl)((ren f s)(1+offset))((ren f s)(4+offset)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact actual]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact actual]];repeat first[split|exact tt|apply eq_reflexivity|exact eb|exact el]. }
 cbn [rename_formula];apply and_intro;[exact dom|].
 eapply (body K (ren f p)(ren f old_table)(pars(ren f q))(ren f box)(rn f d)(rn f n)(rn f x)(rn f l)(rn f g)(rn f h)y
 (rn f cap) (rn f N)(rn f t)(rn f bl)(rn f j)(rn f bh)((ren f s)(5+offset))(Succ(rn f m))((ren f s)(1+offset))((ren f s)(4+offset))(rn f J)((ren f s)(6+offset))(Succ(rn f k))(Succ(rn f depth)));
 [exact pp|exact (ArithmeticRankedOccurrenceInduction.lift_model G old_table K f mv model0)|get qq|exact mm|exact ax|exact sx|get copies|exact oo|get data|exact cp|exact xx].
Qed.
Theorem copied G X p q box d n x l g h N D A t cv i j al ah bl bh k depth m u a I J s offset
 (T:derives G(ready X))(P:derives G(models p))(Q:derives G(models q))(M:derives G(cm box))
 (old:derives G(label X N D A t cv i j al ah bl bh))(arg:derives G(row p d n x l g h))(sc:derives G(scope p n x))
 (action:derives G(move box k x l (lam A t)(bind cv i al bl)u a))
 (selected:derives G(sel p depth k (lam A t)(bind cv i al bl) g))
 (record:derives G(side (rk q)(q 4)m u a I J s offset)):derives G(And(Eq i I)(Eq j J)).
Proof.
 eapply (from_entry G (src X) p q box Zero d n x l g h (Succ N) A t cv i j al bl bh k depth m u a I J s offset);
 [unfold src,model;get T|exact P|exact Q|exact M|eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact old|
 exact arg|exact sc|exact action|exact selected|exact record].
Qed.
End ArithmeticFusedOccurrenceCopyRetained.
Print Assumptions ArithmeticFusedOccurrenceCopyRetained.copied.
