(** Initialize the source applicative table at the actual selected variable
    call. Its domain grade comes from the lexical declaration. The table
    labels the same classifier that the certified substitution copies. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticUniformStampObservers ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFormulaActions
 ArithmeticHereditaryNormalSetup ArithmeticSelectedStampSupply ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead
 ArithmeticSelectedStampStorage ArithmeticTypedSourceProductTyping ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticFusedSymbolicClassifierRank
 ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicFiringProduct ArithmeticFusedSelectedObserver ArithmeticFusedSelectedClassifier
 ArithmeticFusedSelectedCall ArithmeticFusedSelectedSpineStart ArithmeticFusedSelectedSpineSyntax ArithmeticFusedSelectedSpineTable
 ArithmeticFusedSelectedApplication ArithmeticOriginalApplicationOccurrences ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticTypedOffsetPrefix
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticCapturedBetaEndpoint.
Module ArithmeticFusedSelectedSpineCall.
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
Lemma slots_comp X p s r d B l h t W T C Q f z:
 slots X (act z(act f p))(act z(act f s))(act z(act f r)) d B l h t W T C Q=
 slots X (act (fun i=>z(f i)) p)(act (fun i=>z(f i)) s)(act (fun i=>z(f i)) r) d B l h t W T C Q.
Proof. unfold slots,act,ArithmeticUniformStampObservers.rank_size;rewrite !rename_term_comp;reflexivity. Qed.
Lemma owners_comp X p f z:owners X (act z(act f p))=owners X (act (fun i=>z(f i))p).
Proof. unfold owners,act,ArithmeticUniformStampObservers.guard_size,ArithmeticUniformStampObservers.rank_size;rewrite !rename_term_comp;reflexivity. Qed.
Definition body_equal G P n D A B B' c a i b j (eq:derives G (Eq B B'))(source:derives G(formed P n D A B c a i b j)):derives G(formed P n D A B' c a i b j).
Proof.
 pose proof (eq_subst G B B' (formed (rename_parameters S P)(shift_term n)(shift_term D)(shift_term A)(Var 0)(shift_term c)(shift_term a)(shift_term i)(shift_term b)(shift_term j))eq) as p.
 unfold inst in p;rewrite !ArithmeticTypedSourceProductTyping.components_subst,!ArithmeticHereditaryNormalSetup.parameters_inst,!instantiate_shift_term in p;exact (p source).
Defined.
Definition run_equal G n B B' v old new (eq:derives G(Eq B B'))(R:run G n B v old new):run G n B' v old new.
Proof.
 destruct R as [W T m op C H Q mc mq e a b].
 refine (ArithmeticFusedSymbolicClassifierAdvance.Advanced _ _ _ _ _ _ W T m _ C H Q mc mq e a b).
 eapply ArithmeticFactTransport.transport;[|exact op];repeat first [split|exact tt|apply eq_reflexivity|exact eq].
Defined.
Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j fn arg before new extra result
 (M:derives G(ready X))(F:sweep G p old s d r P)
 (initial:derives G(input X (root(s 1)a)body))(saved:derives G(origin X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(op x)(pi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (shape:derives G(Eq (a 3)(app fn arg)))(R:run G (s 1)(a 3)(r 6)before new)
 (go:forall K g Y table o,mv G K g->obs Y=rename_parameters g (obs X)->derives K(ready Y)->
   derives K(model Y (Succ(rn g(s 1)))(env(rn g(a 1))(rn g(a 2)))table)->
   derives K(orig Y (Succ(rn g(s 1)))(env(rn g(a 1))(rn g(a 2)))(rn g fn)(rn g arg)(sort(rn g(a 8)))o)->
   derives K(row Y table(app(rn g fn)(rn g arg))(sort(rn g(a 8)))(label o))->
   derives K(ArithmeticSelectedStampStorage.sel (obs Y)(selections Y)(Succ(rn g(s 1)))Zero(app(rn g fn)(rn g arg))(label o)(rn g(a 7)))->
   forall W T C Q,ask K (slots Y (act g p)(act g s)(act g r)(rn g d)(app(rn g fn)(rn g arg))(label o)Zero(rn g new)W T C Q)
   (owners Y (act g p))(rn g extra)(rename_formula g result)):derives G result.
Proof.
 pose (call:=ArithmeticLambdaCallOrigin.at_call G X (root(s 1)a)body U V l h tag flag cut D x A B i (s 7)j(s 10)M saved prefix operator index grades).
 pose (e:=symmetry _ _ _ (and_left _ _ _ call));pose (source:=and_left _ _ _ initial).
 pose (components:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ source))).
 pose (form:=body_equal G (obs X)(s 1)(a 1)(a 2)(a 3)(app fn arg)(a 5)(a 6)(a 7)(a 8)(a 9) shape components).
 pose (advanced:=run_equal G (s 1)(a 3)(app fn arg)(r 6) before new shape R).
 eapply (ArithmeticSelectedStampSupply.supply G (obs X));[exact (and_left _ _ _ M)|].
 intros J f S1 F0 Z0 V0 H0 m Q m0 frame0 _ _;pose (Y:=Settings Q F0 Z0 V0 H0).
 pose proof (m _ form) as ff;rewrite ArithmeticTypedSourceProductTyping.components_rename,ArithmeticBinaryConstructors.binary_rename in ff.
 pose proof (ArithmeticFusedSymbolicFiringProduct.up _ _ _ _ _ _ _ _ m advanced) as operational;rewrite ArithmeticBinaryConstructors.binary_rename in operational.
 eapply (ArithmeticFusedSelectedSpineStart.at_firing J Y S1 (rn f(a 1))(rn f(a 2))(rn f fn)(rn f arg)(rn f(a 5))(rn f(a 6))(rn f(a 7))(rn f(a 8))(rn f(a 9))
  (act f p)(act f s)(act f r) old (rn f d) _ (rn f before)(rn f new)(rn f extra));
 [exact m0|exact frame0|exact ff|exact (ArithmeticUniformSweepBeta.lift _ _ _ _ _ _ _ _ _ m F)|exact (m _ e)|exact operational|].
 intros K z table o mz tbl src line guard W T C Q0;pose (g:=fun j=>z(f j));pose (both:=ArithmeticSourceStageSelection.compose G J K f z m mz).
 unfold act in tbl,src,line,guard;repeat rewrite rename_term_comp in tbl;repeat rewrite rename_term_comp in src;repeat rewrite rename_term_comp in line;repeat rewrite rename_term_comp in guard.
 pose proof (mz _ m0) as mk;rewrite ArithmeticSelectedStampLeaves.ready_ren in mk.
 rewrite slots_comp,owners_comp,!rename_term_comp,ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K g (ren z Y)table o both);[exact (ArithmeticCapturedBetaEndpoint.model_comp (obs X) f z)|exact mk|exact tbl|exact src|exact line|exact guard].
Qed.
End ArithmeticFusedSelectedSpineCall.
Print Assumptions ArithmeticFusedSelectedSpineCall.at_selected.
