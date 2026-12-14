From ManuscriptFundedWeakLookup Require Import Walk Scratch Funds.
From ManuscriptFormationGraph Require CutFrames CutAppTips CutAppBase CutBranches.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedDepth Require Depth.
From PTSrk.SelfConsistency Require Import ArithmeticIndexOffset ArithmeticFusedContextRecovery ArithmeticNaturalFunctionality
 ArithmeticDigitBounds ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation old e:= (fact(e 2)(Succ(e 1))). Local Abbreviation recv e:=(fact(e 6)(Succ(e 5))).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation L:=and_left. Local Abbreviation R:=and_right.
Lemma index_amount G k d u i j (eq:derives G(Eq d u))(offset:derives G(ArithmeticIndexOffset.offset k d i j)):
 derives G(ArithmeticIndexOffset.offset k u i j).
Proof.
 pose proof(eq_subst G d u(ArithmeticIndexOffset.offset(shift_term k)(Var 0)(shift_term i)(shift_term j)))as move.
 unfold inst in move;rewrite !ArithmeticIndexOffset.offset_subst in move;cbn [subst_term replace_zero] in move;
 rewrite !ArithmeticEquality.instantiate_shift_term in move;exact(move eq offset).
Qed.
Theorem from_models G e w T seed n0 g n m i j A Y v M
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (low:derives G(Le(it 1024(e 1))(e 7)))(high:derives G(Le(it 1024(e 7))(e 5)))
 (initial:derives G(Original.data e n0 g))(tr:derives G(CutFrames.traces false e w T seed))
 (depth:derives G(old e Natural[w 0;n]))(ctx:derives G(old e Context[n;w 1]))
 (lk:derives G(old e Lookup[w 1;i;A]))(current:derives G(recv e Natural[w 2;m]))
 (dest:derives G(recv e Context[m;w 3]))(image:derives G(CutSpine.act_term false e(w 5)(w 4) A Y))
 (index:derives G(ArithmeticIndexOffset.offset(w 5)(w 4)i j))
 (cm:derives G(raw(Scratch.width(e 7))M))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))):derives G(recv e Lookup[w 3;j;Y]).
Proof.
 pose(W:=e 1);pose(b:=e 7);pose(X:=Scratch.width b);pose(p:=Walk.params e w v n0 X M).
 pose(src:=L _ _ _(R _ _ _ setup));pose(dst:=L _ _ _(L _ _ _ setup)).
 assert(root:derives G(old e Natural[e 12;n0]))by component initial.
 assert(succ:derives G(old e Natural[e 15;Succ n0]))by component initial.
 pose(info:=Depth.from_frame G false e w T seed n0 n setup geo tr root succ depth).
 pose(same:=L _ _ _(Depth.amount info));pose(amt:=R _ _ _(Depth.amount info)).
 pose(num:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst current(Depth.current info)).
 assert(mc:derives G(Le m b)).
 { eapply left_equality;[exact(ArithmeticEquality.symmetry _ _ _ num)|].
   eapply transitive;[apply ArithmeticTermTowerBounds.sum_bound;[exact(Workspace.field _ _ _ _ _ 1 depth)|exact amt]|].
   exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 2 1024 ltac:(lia) G W)low). }
 pose(cert:=CutAppTips.certified G false e w T seed geo setup tr).
 pose(price:=Scratch.context_fits G m(w 3)b mc(CutAppBase.field _ _ w 3 ltac:(lia)cert)).
 pose(cd:=ArithmeticFusedContextRecovery.recover G(e 5)(e 6)X M (invoke Context[m;w 3])m(w 3) dst cm price dest(reflexive _ _)).
 assert(ready:derives G(ArithmeticOffsetLookupOperations.ready(State.P p)(p 0)(p 1)(p 2)(p 3))).
 { exact(and_intro _ _ _ bank(and_intro _ _ _ src(and_intro _ _ _ dst(and_intro _ _ _ (reflexive _ _)(ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ bank))))). }
 assert(fund:derives G(Funds.funds e p)).
 { unfold Funds.funds;apply and_intro;[exact ready|];apply and_intro;[exact cm|];apply and_intro;[exact(transitive _ _ _ _ (Scratch.serial G b)high)|].
   apply and_intro;[exact(transitive _ _ _ _ (Scratch.heads G b)high)|];apply and_intro.
   - exact(transitive _ _ _ _ (Scratch.images G W)(transitive _ _ _ _ low(ArithmeticTermTowerBounds.increasing 128 G b))).
   - apply and_intro;[apply reflexive|];apply and_intro;[exact(L _ _ _(R _ _ _ tr))|].
     apply and_intro;[component initial|]. exact(R _ _ _(R _ _ _(R _ _ _(R _ _ _(R _ _ _ geo))))). }
 pose(mapping:=Walk.mapped G e w T seed n0 n m setup geo tr root succ depth current v X M fund ctx cd).
 pose(scope:=ArithmeticOffsetLookupOperations.lookup_scope G(State.P p)(e 1)(e 2)(e 5)(e 6)n(w 1)i A ready ctx lk).
 pose(edge:=Actions.recover G e v n(w 5)(w 4) A Y bank ltac:(component geo)
   (transitive _ _ _ _ amt(Funds.source_in G p))(Depth.cutoff info)scope image).
 eapply(ArithmeticOffsetLookupSyntax.use_map G(State.P p)(e 1)(e 2)(e 5)(e 6)(w 1)(w 3)(w 5)(w 7)i A j Y).
 - exact mapping.
 - exact(transitive _ _ _ _ (L _ _ _(R _ _ _ tr))(Funds.source_in G p)).
 - exact lk.
 - exact(index_amount _ _ _ _ _ _ same index).
 - eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|exact same|apply eq_reflexivity|apply eq_reflexivity|exact edge].
Qed.
Print Assumptions from_models.
