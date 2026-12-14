(** The same selected firing supplies the query table, source tree, replacement
    rank, and the live classifier. The inherited root may be followed through
    either physical child using QueryChildren. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticUniformStampObservers ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampSupply ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticTypedSourceProductTyping ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSelectedObserver ArithmeticFusedSelectedClassifier
 ArithmeticFusedSelectedCall ArithmeticFusedSelectedSpineStart ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable
 ArithmeticFusedSelectedApplication ArithmeticOriginalApplicationOccurrences ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticCapturedBetaEndpoint ArithmeticParallelPassViewSyntax ArithmeticObservedPassScope ArithmeticParallelPassObservation ArithmeticUniformRankedNodes ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepSite ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuery ArithmeticFusedSelectedLive ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQueryChildren ArithmeticFusedSelectedSpineCall.
Module ArithmeticFusedSelectedQueryCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation root:=ArithmeticFusedSelectedCall.root. Local Abbreviation input:=ArithmeticLambdaCallOrigin.input.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation op:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation env:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation formed:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation sweep:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation run:=ArithmeticFusedSymbolicClassifierAdvance.advanced. Local Abbreviation model:=ArithmeticFusedSelectedSpineTable.model.
Local Abbreviation row:=ArithmeticFusedSelectedSpineSyntax.row. Local Abbreviation label:=ArithmeticFusedSelectedApplication.label.
Local Abbreviation ask:=ArithmeticFusedSelectedObserver.output. Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots.
Local Abbreviation owners:=ArithmeticFusedSelectedClassifier.owners.
Local Abbreviation fs:=(nat->term). Local Abbreviation chart:=ArithmeticFusedSelectedSpineTable.model.
Local Abbreviation inherited:=ArithmeticFusedSelectedQueryChildren.inherited. Local Abbreviation checked:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation book:=ArithmeticFusedSelectedQueryTable.book.
Local Abbreviation bound:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active.
Local Abbreviation prev:=ArithmeticUniformRankedNodes.pars. Local Abbreviation model0:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation entry:=ArithmeticRankedRedexCases.entry. Local Abbreviation cost:=ArithmeticObservedPassScope.cost.
Definition operand (p:fs)d n (w:fs) h:=And(model0 p)(entry p d n(w 5)(w 6)(w 7)h).
Lemma operand_ren p d n w h f:rename_formula f(operand p d n w h)=operand(act f p)(rn f d)(rn f n)(act f w)(rn f h).
Proof. unfold operand,model0,entry;cbn [rename_formula];rewrite ArithmeticRankedRedexProgram.model_rename,ArithmeticRankedRedexProgram.fact_rename;reflexivity. Qed.
Lemma active_control p q r d n t h (E:forall j,q j=r j):active p q d n t h=active p r d n t h.
Proof.
 unfold active;f_equal.
 - unfold ArithmeticUniformSweepSite.supplied,ArithmeticParallelPassObservation.frame,cost,ArithmeticParallelPassViewSyntax.radius;repeat rewrite E;reflexivity.
 - f_equal;unfold ArithmeticUniformSweepSite.allowed;apply ArithmeticRankedOccurrenceInduction.test_ext.
   intros [|[|[|[|[|[|[|[|i]]]]]]]];first [apply E|reflexivity].
Qed.
(** The query table retains the source context, binder and physical operand
    used by the caller. These are equalities of the actual EA expressions. *)
Definition source_fields X Y (s a r w:fs) g:Prop:=
 obs Y=rename_parameters g(obs X) /\ w 0=Succ(rn g(s 1)) /\ w 1=env(rn g(a 1))(rn g(a 2)) /\
 w 3=rn g(s 1) /\ w 4=Zero /\ w 5=rn g(r 6) /\ w 6=rn g(r 7) /\ w 7=rn g(a 7).
Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j fn arg before new control result
 (M:derives G(ready X))(F:sweep G p old s d r P)
 (initial:derives G(input X (root(s 1)a)body))(saved:derives G(origin X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(op x)(pi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (shape:derives G(Eq (a 3)(app fn arg)))(R:run G (s 1)(a 3)(r 6)before new)
 (pass:derives G(ArithmeticParallelPassObservation.frame control))
 (go:forall K g Y w history v oldLabel mark actualFlag,mv G K g->source_fields X Y s a r w g->derives K(ready Y)->
   derives K(chart Y (w 0)(w 1)(w 2))->derives K(book Y w(history 29))->history 30=bound Y w->
   derives K(checked(box w))->derives K(operand v (rn g d)(w 3)w(rn g(r 8)))->
   derives K(inherited Y w(app(rn g fn)(rn g arg))(sort(rn g(a 8)))oldLabel(rn g new)mark)->
   derives K(active history (act g control)(rn g d)(w 3)(rn g new)Zero)->
   derives K(ArithmeticFusedSelectedLive.exact_stamp history (rn g d)(w 3)(rn g new)mark Zero actualFlag)->derives K(rename_formula g result)):derives G result.
Proof.
 pose (call:=ArithmeticLambdaCallOrigin.at_call G X (root(s 1)a)body U V l h tag flag cut D x A B i (s 7)j(s 10)M saved prefix operator index grades).
 pose (e:=and_left _ _ _ call).
 pose (right:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.right _ _ _ _ _ _ _ F))).
 pose (models:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 pose (fields:=fun j=>match j with 5=>r 6|6=>r 7|_=>a 7 end).
 assert (operand0:derives G(operand (prev p)d(s 1)fields(r 8))).
 { apply and_intro;[eapply and_left;eapply and_right;exact models|].
   eapply ArithmeticFactTransport.transport;[|exact right];repeat first [split|exact tt|apply eq_reflexivity|exact e]. }
 eapply (ArithmeticFusedSelectedSpineCall.at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j fn arg before new (cost control) result M F initial saved prefix operator index grades shape R).
 intros J f Y table o m original_parameters Y0 table0 original line guard W T C Q K z physical C0 mark freshFlag mz packet.
 pose (q:=slots Y (act f p)(act f s)(act f r)(rn f d)(app(rn f fn)(rn f arg))(label o)Zero(rn f new)W T C Q).
 pose (owner:=owners Y (act f p));pose (fz:=fun k=>z(f k));pose (ctrl:=act fz control).
 pose (both:=ArithmeticSourceStageSelection.compose G J K f z m mz).
 pose proof (both _ pass) as pc;rewrite ArithmeticParallelPassObservation.frame_rename in pc.
 assert (obj:ArithmeticFusedSelectedObserver.packet K physical (act z q)(act z owner)(cost ctrl) C0 mark freshFlag).
 { unfold ctrl;rewrite <-ArithmeticObservedPassScope.cost_ren;unfold fz;rewrite <-rename_term_comp;exact packet. }
 pose proof (mz _ line) as rz;rewrite ArithmeticFusedSelectedSpineSyntax.row_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren in rz.
 pose proof (mz _ guard) as gz;unfold ArithmeticSelectedStampStorage.sel in gz;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedSelectedSpineSyntax.label_ren in gz.
 pose (Xk:=ren z Y);pose (qk:=act z q);pose (ok:=act z o).
 eapply (ArithmeticFusedSelectedQueryStart.at_packet K Xk (Succ(rn z(rn f(s 1)))) (rn z(env(rn f(a 1))(rn f(a 2))))(rn z table)
  (rn z(rn f fn))(rn z(rn f arg))(rn z(sort(rn f(a 8)))) ok(rn z(rn f(a 7)))physical qk (act z owner)ctrl C0 mark freshFlag _ obj pc rz gz).
 - unfold qk,q,act;cbn [slots];rewrite ArithmeticBinaryConstructors.binary_rename;apply eq_reflexivity.
 - unfold qk,q,act;cbn [slots];rewrite ArithmeticFusedSelectedSpineSyntax.label_ren;apply eq_reflexivity.
 - intros L k0 tab mj w fixed bk cm current started literal.
   pose (all:=ArithmeticSourceStageSelection.compose G K L fz k0 both mj);pose (g:=fun k=>k0(fz k)).
   pose proof (mj _ (mz _ Y0)) as ry;rewrite !ArithmeticSelectedStampLeaves.ready_ren in ry.
   pose proof (mj _ (mz _ table0)) as rt;rewrite !ArithmeticFusedSelectedSpineTable.model_ren in rt.
   pose proof (all _ operand0) as ro;rewrite operand_ren in ro.
   rewrite !ArithmeticDomainSyntax.rename_formula_comp.
   eapply (go L g (ren k0 Xk)w fixed (act g(prev p))(rn k0(label ok))(rn k0 mark)(rn k0 freshFlag)all);[|exact ry|exact rt|exact bk|reflexivity|exact cm| | | |].
   + unfold source_fields;split.
     * change (rename_parameters k0(rename_parameters z(obs Y))=rename_parameters g(obs X));rewrite original_parameters,!ArithmeticCapturedBetaEndpoint.model_comp;reflexivity.
     * unfold w,ArithmeticFusedSelectedQueryStart.setup,qk,q,act,g,fz;cbn [slots rename_term];repeat rewrite ArithmeticBinaryConstructors.binary_rename;repeat rewrite rename_term_comp;repeat split.
   + unfold operand in ro|-*;unfold fields,g,fz,w,ArithmeticFusedSelectedQueryStart.setup,qk,q,act;cbn [slots];rewrite !rename_term_comp;exact ro.
   + change (derives L(inherited (ren k0 Xk) w(app(rn k0(rn z(rn f fn)))(rn k0(rn z(rn f arg))))
       (rn k0(rn z(sort(rn f(a 8)))))(rn k0(label ok))(rn k0(rn z(rn f new)))(rn k0 mark))) in current.
     repeat rewrite ArithmeticArgumentPruning.unary_rename in current;repeat rewrite rename_term_comp in current;exact current.
   + change (derives L(active fixed (act k0 ctrl)(rn k0(rn z(rn f d)))(w 3)(rn k0(rn z(rn f new)))Zero)) in started.
     repeat rewrite rename_term_comp in started.
     rewrite <- (active_control fixed (act k0 ctrl)(act g control));[exact started|intro t;unfold ctrl,act,g;apply rename_term_comp].
   + change (derives L(ArithmeticFusedSelectedLive.exact_stamp fixed (rn k0(rn z(rn f d)))(w 3)(rn k0(rn z(rn f new)))(rn k0 mark)Zero(rn k0 freshFlag))) in literal.
     repeat rewrite rename_term_comp in literal;exact literal.
Qed.
End ArithmeticFusedSelectedQueryCall.
Print Assumptions ArithmeticFusedSelectedQueryCall.at_selected.
