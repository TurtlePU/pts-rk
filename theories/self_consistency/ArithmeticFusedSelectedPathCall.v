(** Install the all-depth chart at the actual selected contraction and retain the exact live physical mark. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticUniformStampObservers ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampSupply ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticTypedSourceProductTyping ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSelectedObserver ArithmeticFusedSelectedClassifier
 ArithmeticFusedSelectedCall ArithmeticFusedSelectedSpineStart ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable
 ArithmeticFusedSelectedApplication ArithmeticOriginalApplicationOccurrences ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticCapturedBetaEndpoint ArithmeticParallelPassViewSyntax ArithmeticObservedPassScope ArithmeticParallelPassObservation ArithmeticUniformRankedNodes ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepSite ArithmeticRankedRedexCases ArithmeticRankedRedexProgram ArithmeticOccurrenceCopyDescent ArithmeticFusedSelectedQuery ArithmeticFusedSelectedLive ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryStart ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQueryChildren ArithmeticFusedSelectedSpineCall ArithmeticFusedSelectedQueryCall ArithmeticFusedSelectedPathHistory ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedPathTable ArithmeticCheckerFacts.
Module ArithmeticFusedSelectedPathCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation root:=ArithmeticFusedSelectedCall.root. Local Abbreviation input:=ArithmeticLambdaCallOrigin.input.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation op:=(unary TVar). Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort).
Local Abbreviation sweep:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation run:=ArithmeticFusedSymbolicClassifierAdvance.advanced.
Local Abbreviation checked:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation book:=ArithmeticFusedSelectedPathTable.book. Local Abbreviation bound:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation active:=ArithmeticFusedSelectedQueryStart.active. Local Abbreviation literal:=ArithmeticFusedSelectedLive.exact_stamp.
Local Abbreviation operand:=ArithmeticFusedSelectedQueryCall.operand. Local Abbreviation source_fields:=ArithmeticFusedSelectedQueryCall.source_fields.
Local Abbreviation prepared:=ArithmeticFusedSelectedPathStart.prepared.
Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j fn arg before new control result
 (M:derives G(ready X))(F:sweep G p old s d r P)
 (initial:derives G(input X (root(s 1)a)body))(saved:derives G(origin X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(op x)(pi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (shape:derives G(Eq (a 3)(app fn arg)))(R:run G (s 1)(a 3)(r 6)before new)
 (pass:derives G(ArithmeticParallelPassObservation.frame control))
 (go:forall K g Y Q w history v oldLabel mark actualFlag,mv G K g->source_fields X Y s a r w g->
   w 12=app(rn g fn)(rn g arg)->w 13=oldLabel->derives K(ready Y)->derives K(checked(box w))->
   derives K(operand v(rn g d)(w 3)w(rn g(r 8)))->
   derives K(prepared Y Q w(app(rn g fn)(rn g arg))oldLabel(rn g new)mark)->derives K(book Y Q w(history 29))->history 30=bound Y w->
   derives K(active history(act g control)(rn g d)(w 3)(rn g new)Zero)->
   derives K(literal history(rn g d)(w 3)(rn g new)mark Zero actualFlag)->derives K(rename_formula g result)):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedQueryCall.at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j fn arg before new control result
   M F initial saved prefix operator index grades shape R pass).
 intros K g Y w hist v oldLabel mark flag0 mk src my prior _ _ cm argRank inherited live stamp.
 destruct src as [oy [n0 [ctx0 [n3 [cut0 [t5 [t6 g7]]]]]]].
 pose(typed:=ArithmeticFusedSelectedPathHistory.root_typing _ _ _ _ _ _ _ _ _ prior inherited).
 pose proof(mk _ (ArithmeticUniformSweepBetaSource.arg_scope _ _ _ _ _ _ _ F))as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 pose proof(mk _ (and_left _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F)))as models;rewrite ArithmeticCheckerFacts.model_rename in models.
 eapply(ArithmeticFusedSelectedPathHistory.launch K Y w hist(act g control)v(rn g d)(app(rn g fn)(rn g arg))(sort(rn g(a 8)))
   oldLabel(rn g new)mark flag0(rn g(r 8))(rn g(p 1))(rn g(p 3))_ my cm argRank models);[rewrite n3,t5;exact sc|exact typed|exact inherited|exact cut0|exact live|exact stamp|].
 intros J f Q q next move rootT rootL prefix0 Y1 my0 cm0 ar0 init table sz act0 exact0.
 pose(gg:=fun k=>f(g k));pose(both:=ArithmeticSourceStageSelection.compose G K J g f mk move).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp in rootT,init.
 repeat rewrite rename_term_comp in init.
 rewrite !rename_term_comp in ar0,act0,exact0.
 eapply(go J gg(ren f Y)Q q next(act f v)(rn f oldLabel)(rn f mark)(rn f flag0)both);[|exact rootT|exact rootL|exact my0|exact cm0|exact ar0|exact init|exact table|exact sz| |exact exact0].
 - unfold source_fields;split.
   + change(rename_parameters f(obs Y)=rename_parameters gg(obs X));rewrite oy,ArithmeticCapturedBetaEndpoint.model_comp;reflexivity.
   + repeat rewrite prefix0 by lia;rewrite n0,ctx0,n3,cut0,t5,t6,g7;cbn [rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,!rename_term_comp;repeat split.
 - rewrite <-(ArithmeticFusedSelectedQueryCall.active_control next(act f(act g control))(act gg control));[exact act0|intro k;unfold act,gg;apply rename_term_comp].
Qed.
End ArithmeticFusedSelectedPathCall.
Print Assumptions ArithmeticFusedSelectedPathCall.at_selected.
