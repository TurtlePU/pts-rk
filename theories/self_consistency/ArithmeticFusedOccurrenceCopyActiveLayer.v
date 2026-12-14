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
 ArithmeticFusedOccurrenceCopyActiveNodes ArithmeticFusedOccurrenceCopyActivePrices ArithmeticFusedOccurrenceCopyActiveBinder ArithmeticFusedOccurrenceCopyShiftLayer
 ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyActiveLayer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rg:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation copied:=ArithmeticFusedOccurrenceCopyActiveChildren.copied.
Local Abbreviation header:=ArithmeticFusedOccurrenceCopyShiftLayer.header. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation back:=ArithmeticFusedOccurrenceCopyNodes.backward.
Local Abbreviation tag:=ArithmeticFusedOccurrenceCopyTreeView.tag. Local Abbreviation mark:=ArithmeticFusedOccurrenceCopyTreeView.mark.
Local Abbreviation nx:=ArithmeticFusedOccurrenceCopyTreeView.next. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings.
Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.motive. Local Abbreviation od:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation slots:=ArithmeticFusedOccurrenceCopyActiveSite.slots. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(ArithmeticUniformStampObservers.guard_size p)n k t l g.
Definition child Q p cb P s r n t l:=Or(good Q p n t l)(copied Q p cb P s r n t l).
Definition goal Q p cb P s r b v (z:fs):=And(And(child Q p cb P s r(z 1)(z 2)(z 4))(child Q p cb P s r(nx b(z 1))(z 3)(z 5)))(header Q p b v z).
Lemma goal_ren Q p cb P s r b v z f:rename_formula f(goal Q p cb P s r b v z)=goal Q(ren f p)(ren f cb)(rg f P)(ren f s)(ren f r)b v(ren f z).
Proof.
 unfold goal,child;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyTreeLive.good_ren,!ArithmeticFusedOccurrenceCopyActiveChildren.copied_ren.
 f_equal;[destruct b;reflexivity|];destruct b,v;unfold header,ArithmeticFusedOccurrenceCopyMotive.answers,key;first[rewrite ArithmeticFusedOccurrenceCopyRequests.responds_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename;reflexivity|rewrite ArithmeticRankedOccurrenceInduction.test_rename;reflexivity|reflexivity].
Qed.
Record location G Q p cb P s r b v (z:fs) f x j i fl xl cap fg fh xg xh k y l g:=Location{
 current:derives G(entry(pars p)(z 0)(z 1)(source(shape b v)z)(stamp(shape b v)z)(grade(shape b v)z)(flag(shape b v)));
 current_children:data G(shape b v)(pars p)z;
 prior:derives G(good Q p(Succ(z 1))(binary(tag b v)f x)(mark b j i fl xl));
 prior_left:derives G(row p cap(Succ(z 1))f fl fg fh);prior_right:derives G(row p cap(nx b(Succ(z 1)))x xl xg xh);
 offset:derives G(action(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))k(z 1)y l g Zero);
 lexical:derives G(sel p(Succ(z 1))k(binary(tag b v)f x)(mark b j i fl xl)g);
 copied_node:derives G(moves cb k y l(binary(tag b v)f x)(mark b j i fl xl)(source(shape b v)z)(stamp(shape b v)z))
}.
Definition route G Q p (b v:bool)(z:fs) f x j i fl xl xg:Type:=
 if b then if v then back G Q p(Succ(z 1))(binary TLam f x)(bind j i fl xl)(z 1)(source(Binder true)z)(stamp(Binder true)z) else unit
 else derives G(Imp(key Q true p(Succ(z 1))f fl xg j)(key Q true p(z 1)(z 2)(z 4)xg j)).
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem kept G Q p v0 s r P cb d b v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p v0 s d r P)(M:derives G(cm cb))(L:location G Q p cb P s r b v z f x j i fl xl cap fg fh xg xh k y l g)
 (typed:route G Q p b v z f x j i fl xl xg):derives G(goal Q p cb P s r b v z).
Proof.
 destruct L as [rt kids old lc rc on selected act].
 pose (mm:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 assert (D:derives G(And(copied Q p cb P s r(z 1)(z 2)(z 4))(copied Q p cb P s r(nx b(z 1))(z 3)(z 5)))).
 { destruct b.
   - eapply (ArithmeticFusedOccurrenceCopyActiveChildren.binder G Q p v0 s r P cb d(z 1)k y l g v f x j i fl xl(z 2)(z 3)(grade(shape true v)z)(z 10)(z 4)(z 5)cap fg fh xg xh(z 0)(z 7)(z 9));
     [exact F|exact M|exact on|destruct v;exact old|exact lc|exact rc|destruct v;exact(snd kids)|destruct v;exact selected|destruct v;exact act].
   - eapply (ArithmeticFusedOccurrenceCopyActiveNodes.application G Q od 6 p cb(args P(s 1)(r 6)(r 7)(s 7))cap(z 1)k y l g f x j fl xl fg fh xg xh(z 2)(z 3)(z 10)(z 4)(z 5));
     [exact mm|exact M|exact old|exact lc|exact rc|exact on|exact selected|destruct v;exact act]. }
 apply and_intro;[apply and_intro;apply or_right;get D|].
 destruct b,v.
 - eapply (ArithmeticFusedOccurrenceCopyActiveBinder.lambda G Q p v0 s r P cb d(z 1)k y l g f x j i fl xl(z 2)(z 3)(z 11)(z 10)(z 4)(z 5)cap xg xh(z 0)(z 7)(z 9)(z 6)(z 8)(flag(Binder true)));
   [exact F|exact M|exact on|exact old|eapply and_left;exact rc|exact rt|exact(fst kids)|exact(snd kids)|exact selected|exact act|exact typed].
 - apply eq_reflexivity.
 - eapply (ArithmeticFusedOccurrenceCopyActivePrices.application G Q p v0 s r P cb d(z 1)k y l g f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10)cap xg xh(z 0)(z 7)(z 8));
   [exact F|exact M|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 1 rt)|exact on|exact old|eapply and_left;exact rc|exact(snd kids)|exact selected|exact act|exact typed].
 - eapply (ArithmeticFusedOccurrenceCopyActivePrices.application G Q p v0 s r P cb d(z 1)k y l g f x fl xl j(z 2)(z 3)(z 4)(z 5)(z 10)cap xg xh(z 0)(z 7)(z 8));
   [exact F|exact M|exact(ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 1 rt)|exact on|exact old|eapply and_left;exact rc|exact(snd kids)|exact selected|exact act|exact typed].
Qed.
Theorem inherited G Q p cb P s r b v z (M:derives G(model_at(pars p)))(L:derives G(good Q p(z 1)(source(shape b v)z)(stamp(shape b v)z)))(kids:data G(shape b v)(pars p)z):derives G(goal Q p cb P s r b v z).
Proof.
 pose(D:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p b v(z 1)(z 2)(z 3)(z 4)(z 5)(grade(shape b v)z)(z 10)ltac:(destruct b,v;exact L)).
 pose(H:=ArithmeticFusedOccurrenceCopyTreeLive.origin _ _ _ _ _ _ L).
 apply and_intro;[apply and_intro;apply or_left;get D|].
 destruct b,v;first[apply eq_reflexivity|eapply and_right;exact H|
 eapply ArithmeticFusedOccurrenceCopyPrices.read_entry;[exact M|exact(snd kids)|eapply and_left;exact H]].
Qed.
Definition unpack G Q p cb P s r b v z (H:derives G(goal Q p cb P s r b v z)):
 ArithmeticFusedOccurrenceCopyInduction.layer G Q(active Q od 10)10 p(slots cb(args P(s 1)(r 6)(r 7)(s 7)))b v z.
Proof. split;[destruct b,v;eapply and_left;exact H|destruct b,v;first[exact tt|eapply and_right;exact H]]. Defined.
End ArithmeticFusedOccurrenceCopyActiveLayer.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveLayer.kept.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveLayer.inherited.
