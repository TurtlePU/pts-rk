(** Complete a physical copy node from its selected earlier operand or
    from its retained source constructor. The only constructor-specific
    source input is the true product query on the appropriate side. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData
 ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampProgram ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticOffsetSubstitutionSetup
 ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticFusedOccurrenceCopyTreeView ArithmeticFusedOccurrenceCopyTreeLive
 ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveChildren
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyPrices ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyNodes
 ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyRootedSite ArithmeticFusedOccurrenceCopyRootedChildren ArithmeticFusedOccurrenceCopyRootedBinder ArithmeticFusedOccurrenceCopyCanonicalBinders ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyActiveNodes ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyActiveBinder ArithmeticFusedOccurrenceCopyShiftLayer
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedLayer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation copied:=ArithmeticFusedOccurrenceCopyRootedBinder.copied.
Local Abbreviation header:=ArithmeticFusedOccurrenceCopyShiftLayer.header. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation back:=ArithmeticFusedOccurrenceCopyNodes.backward.
Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark.
Local Abbreviation nx:=ArithmeticFusedOccurrenceCopyTreeView.next. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.motive. Local Abbreviation od:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation slots:=ArithmeticFusedOccurrenceCopyActiveSite.slots. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)n k t l g.
Local Abbreviation orig:=ArithmeticFusedOccurrenceCopyRootedChildren.pos. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyRootedChildren.rooms.
Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation route:=ArithmeticFusedOccurrenceCopyActiveLayer.route.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive.
Definition child Q p cb P s r Z basis n t l:=Or(good Q p n t l)(copied Q p cb P s r Z basis n t l).
Definition goal Q p cb P s r Z basis b v (z:fs):=And(And(child Q p cb P s r Z basis(z 1)(z 2)(z 4))(child Q p cb P s r Z basis(nx b(z 1))(z 3)(z 5)))(header Q p b v z).
Lemma goal_ren Q p cb P s r Z basis b v z f:rename_formula f(goal Q p cb P s r Z basis b v z)=goal Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)(rn f Z)(ren f basis)b v(ren f z).
Proof.
 unfold goal,child;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyTreeLive.good_ren,!ArithmeticFusedOccurrenceCopyRootedBinder.copied_ren.
 f_equal;[destruct b;reflexivity|];destruct b,v;unfold header,ArithmeticFusedOccurrenceCopyMotive.answers,key;first[rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity|rewrite ArithmeticRankedOccurrenceInduction.test_rename;reflexivity|reflexivity].
Qed.

Definition at_site Z p basis a k b v f x j i fl xl z:=orig Z p basis a k(binary(tag b v)f x)(mark b j i fl xl)(source(shape b v)z)(stamp(shape b v)z).
Definition operators G Q p cb P s r Z basis:=forall v z f x j i fl xl cap fg fh xg xh k y l g a,
 loc G(fixed Q)p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g->
 derives G(at_site Z p basis a k false v f x j i fl xl z)->route G(fixed Q)p false v z f x j i fl xl xg.
Theorem kept G Q p callbit s r P cb d b v z f x j i fl xl cap fg fh xg xh k y l g Z basis a
 (F:frame G p callbit s d r P)(M:derives G(cm cb))(T:derives G(model(size(rank p))Z))(B:rooms G p basis)(typed:operators G Q p cb P s r Z basis)
 (L:loc G(fixed Q)p cb P s r b v z f x j i fl xl cap fg fh xg xh k y l g)(pos:derives G(at_site Z p basis a k b v f x j i fl xl z)):
 derives G(goal(fixed Q)p cb P s r Z basis b v z).
Proof.
 assert(H:route G(fixed Q)p b v z f x j i fl xl xg).
 { destruct b;[destruct v;[eapply ArithmeticFusedOccurrenceCopyCanonicalBinders.copy;[exact F|exact M|exact L]|exact tt]|eapply typed;[exact L|exact pos]]. }
 pose(header0:=and_right _ _ _ (ArithmeticFusedOccurrenceCopyActiveLayer.kept G(fixed Q)p callbit s r P cb d b v z f x j i fl xl cap fg fh xg xh k y l g F M L H)).
 destruct L as [rt kids old lc rc on sel act].
 apply and_intro;[|exact header0].
 assert(D:derives G(And(copied(fixed Q)p cb P s r Z basis(z 1)(z 2)(z 4))(copied(fixed Q)p cb P s r Z basis(nx b(z 1))(z 3)(z 5)))).
 { destruct b.
   - eapply(ArithmeticFusedOccurrenceCopyRootedBinder.binder G(fixed Q)p callbit s r P cb d(z 1)k y l g v f x j i fl xl(z 2)(z 3)(grade(shape true v)z)(z 10)(z 4)(z 5)cap fg fh xg xh(z 0)(z 7)(z 9)Z basis a).
     exact T. exact B. destruct v;exact pos. exact F. exact M. exact on. destruct v;exact old. exact lc. exact rc. destruct v;exact(snd kids). destruct v;exact sel. destruct v;exact act.
   - eapply(ArithmeticFusedOccurrenceCopyRootedChildren.application G(fixed Q)p cb(args P(s 1)(r 6)(r 7)(s 7))Z basis a cap(z 1)k y l g f x j fl xl fg fh xg xh(z 2)(z 3)(z 10)(z 4)(z 5)).
     exact T. exact B. destruct v;exact pos. exact(ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F). exact M. exact old. exact lc. exact rc. exact on. exact sel. destruct v;exact act. }
 apply and_intro;apply or_right;[eapply and_left|eapply and_right];exact D.
Qed.
Theorem inherited G Q p cb P s r b v z Z basis(M:derives G(model_at(pars p)))(L:derives G(good Q p(z 1)(source(shape b v)z)(stamp(shape b v)z)))(kids:data G(shape b v)(pars p)z):
 derives G(goal Q p cb P s r Z basis b v z).
Proof.
 pose(D:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p b v(z 1)(z 2)(z 3)(z 4)(z 5)(grade(shape b v)z)(z 10)ltac:(destruct b,v;exact L)).
 apply and_intro;[apply and_intro;apply or_left;[eapply and_left|eapply and_right];exact D|].
 eapply and_right;exact(ArithmeticFusedOccurrenceCopyActiveLayer.inherited G Q p cb P s r b v z M L kids).
Qed.
End ArithmeticFusedOccurrenceCopyRootedLayer.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedLayer.kept.
