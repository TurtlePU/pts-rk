(** Internal rank induction for the initial signed classifier copy, at
    the concrete mark and arbitrary selected index of the actual history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankStampShiftFrame ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticSelectedStampWitness ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftReconstruction
 ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedIndexedBasis ArithmeticFusedSelectedIndexedActivation
 ArithmeticFusedSelectedIndexedLayer ArithmeticFusedSelectedIndexedNode ArithmeticFusedSelectedIndexedPath ArithmeticFusedSelectedIndexedPosition ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkWitness ArithmeticSelectedStampStorage ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedGood.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive ArithmeticFusedSelectedOperandLookup.motive). Local Abbreviation good:=(ArithmeticFusedOccurrenceCopyTreeLive.good Q).
Local Abbreviation state:=ArithmeticFusedSelectedIndexedBasis.basis. Local Abbreviation goal:=ArithmeticFusedSelectedIndexedLayer.goal. Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current.
Local Abbreviation active:=ArithmeticFusedSelectedIndexedActivation.entry. Local Abbreviation fields:=ArithmeticFusedSelectedIndexedActivation.fields.
Theorem tree G X Z P w p A B h0 rootT d n t l g h (H:state G X Z P w p A B h0 rootT)(row:derives G(entry(pars p)d n t l g h))
 (on:derives G(active A(cap X w)n t l)):derives G(good p n t l).
Proof.
 eapply (ArithmeticFusedOccurrenceCopyInduction.run G Q ArithmeticFusedSelectedIndexedActivation.motive 2 p(fields A(cap X w))d n t l g h);
 [eapply and_left;eapply and_right;exact(ArithmeticFusedSelectedIndexedBasis.physical _ _ _ _ _ _ _ _ _ _ H)|exact row| |exact on].
 intros K f bit v s mv;cbn zeta;intros top tests kids enabled.
 pose(Y:=ren f X);pose(ww:=rr f w);pose(pp:=rr f p);pose(Pf:=rp f P);pose(Af:=rn f A).
 change(derives K(active Af(rn f(cap X w))(s 1)(source(shape bit v)s)(stamp(shape bit v)s))) in enabled.
 rewrite ArithmeticFusedSelectedQueryTable.cap_ren in enabled.
 pose(F:=ArithmeticFusedSelectedIndexedBasis.lift _ _ _ _ _ _ _ _ _ _ K f mv H).
 assert(answer:derives K(goal Af(cap Y ww)pp bit v s)).
 { eapply ArithmeticFusedSelectedIndexedActivation.open_entry;[exact(ArithmeticFusedSelectedIndexedBasis.active _ _ _ _ _ _ _ _ _ _ F)|exact enabled|].
 intros J k o move stored;rewrite ArithmeticFusedSelectedIndexedLayer.goal_ren,ArithmeticFusedSelectedQueryTable.cap_ren.
 rewrite ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in stored.
 change(derives K(current pp bit v s))in top;pose proof(move _ top)as rt;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in rt.
 eapply ArithmeticFusedSelectedIndexedNode.node;[eapply ArithmeticFusedSelectedIndexedBasis.lift;[exact move|exact F]|exact rt|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data K pp bit v s J k move kids)|exact stored]. }
 unfold Y,ww in answer;rewrite <-ArithmeticFusedSelectedQueryTable.cap_ren in answer.
 split;[destruct bit,v;eapply and_left;exact answer|destruct bit,v;first[exact tt|eapply and_right;exact answer]].
Qed.
Theorem at_root G X Z P w p A B h0 rootT u m d g h originGrade originFlag
 (H:state G X Z P w p A B h0 rootT)(row:derives G(entry(pars p)d(w 3)u m g h))
 (nf:derives G(ArithmeticHereditaryNormalSyntax.normal(obs X)(w 0)(w 12)))
 (marked:derives G(ArithmeticFusedSelectedTypedMarkWitness.signed X Z(w 0)(w 1)(w 12)rootT originGrade(w 13)originFlag))
 (selected:derives G(ArithmeticSelectedStampStorage.sel(obs X)(selections X)(w 0)(w 4)(w 12)(w 13)(w 7)))
 (copy:derives G(ArithmeticOccurrenceCopyDescent.move(ArithmeticFusedSelectedQuerySource.box w)(w 4)(w 5)(w 6)(w 12)(w 13)u m)):
 derives G(good p(w 3)u m).
Proof.
 pose(typ:=ArithmeticFusedSelectedIndexedBasis.root_type _ _ _ _ _ _ _ _ _ _ H).
 pose(pos:=ArithmeticFusedSelectedIndexedPosition.start _ _ _ _ _ _ _ _ _ (ArithmeticFusedSelectedIndexedBasis.originals _ _ _ _ _ _ _ _ _ _ H)
   (ArithmeticFusedSelectedIndexedBasis.funds _ _ _ _ _ _ _ _ _ _ H)typ selected copy).
 pose(loc:=ArithmeticFusedSelectedIndexedPath.initialize _ _ _ _ _ _ _ pos typ(and_left _ _ _ (ArithmeticFusedSelectedIndexedBasis.path _ _ _ _ _ _ _ _ _ _ H))).
 eapply tree;[exact H|exact row|]. eapply(ArithmeticFusedSelectedIndexedActivation.put G X Z P w A(w 0)(w 1)Zero(w 4)(w 3)(w 5)(w 12)(w 13)u m rootT originGrade originFlag);
 [exact(ArithmeticFusedSelectedIndexedBasis.active _ _ _ _ _ _ _ _ _ _ H)|].
 apply and_intro;[eapply and_right;exact loc|apply and_intro;[eapply and_right;exact marked|apply and_intro;[exact typ|apply and_intro;[exact nf|]]]].
 eapply and_left;eapply and_right;do 2 eapply and_left;exact marked.
Qed.
End ArithmeticFusedSelectedIndexedGood.
Print Assumptions ArithmeticFusedSelectedIndexedGood.tree.
Print Assumptions ArithmeticFusedSelectedIndexedGood.at_root.
