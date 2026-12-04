(** Give the canonical classifier product exactly the original lambda's
    domain and family proof numbers. Its measured height fits the lambda
    occurrence even if its newly serialized proof number is larger. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Node Bank Projection.
From ManuscriptSourceTypingCases Require Abstraction.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationGraph Require RuleGraph GraftBudget MeasuredGraft.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFinalSort Require Universe.
From ManuscriptDomainChoice Require Domain.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags RuleStorage Storage TagPackets.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticSuccessorDeductions ArithmeticCallEnvelope ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation old W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation lam:=RuleGraph.abstraction.
Definition key a p q b:=RuleGraph.digit lam a[p;q;b].

Theorem at_children G (t:env) tags a p q b A ah B bh S0 level rank
 (world:Agreement.trace G t tags)(within:le G(key a p q b)(t 8))
 (original:derives G(old(t 20)(t 21) Tree[key a p q b;RuleGraph.label lam a]))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)lam a))
 (dom:derives G(Domain.rows t tags(a 0)(a 1)(a 4)(a 7)p A ah(a 9)))
 (fam:derives G(Domain.rows t tags(a 3)(ext(a 1)(a 4))(a 5)(a 8)q B bh(a 10)))
 (mid:derives G(model(it 512(t 20))S0(Succ(it 512(t 20)))))
 (maximum:derives G(old(it 512(t 20))S0 Maximum[Succ(a 9);a 10;level]))
 (number:derives G(old(it 512(t 20))S0 Natural[rank;level])):
 FormationChoice.selected G t tags(a 0)(a 1)(pi(a 4)(a 5))(TypingProgram.prod(a 7)(a 8)A B)level.
Proof.
 pose(W:=t 20). pose(z:=Abstraction.regs a level rank).
 pose(ps:=[p;q;b]). pose(h:=codes ps).
 pose(entry:=Agreement.entry _ _ _ world). pose(oldraw:=and_left _ _ _(and_left _ _ _ entry)).
 pose(resources:=and_left _ _ _(and_right _ _ _ entry)).
 pose(raw:=Resources.original _ _ resources). pose(dim:=Resources.depth _ _ resources).
 assert(height_space:le G(Workspace.price(t 0))(t 18))by(do 7 eapply and_right;exact entry).
 pose(floor:=Universe.lower _ _ entry).
 assert(lift:forall i,i<=2442->le G(it i W)(t 0))by(intros i ok;eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact ok|exact floor]).
 pose(old_gd:=Carriers.guards _ _ _ _ _ _ _ oldraw mid(ArithmeticTermTowerBounds.increasing 512 G W)guard).
 pose(gd:=Abstraction.make_guard _ _ _ _ _ _ old_gd number maximum).
 pose(raw_gd:=Carriers.guards _ _ _ _ _ _ _ mid raw(lift 512 ltac:(lia))gd).
 pose(high:=Projection.last G(RuleGraph.label lam a)(RuleGraph.key lam a)ps).
 pose(cost:=transitive _ _ _ _ high(Workspace.field _ _ _ _ _ 0 original)).
 assert(fit:Workspace.small G z(Node.field W)).
 { intro i;destruct(Compare_dec.lt_dec i 12)as [inside|outside].
   - exact(Projection.small G _ S0 z gd i inside).
   - unfold z,Abstraction.regs;rewrite nth_overflow;[apply zero|cbn;lia]. }
 pose(above:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 768 G W)(lift 768 ltac:(lia))).
 pose(px:=Workspace.price(Node.field W)).
 assert(envs:ArithmeticCallEnvelope.field_envelopes G(GraftBudget.budget px h)[p;q]).
 { assert(small:le G h px).
   { exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ cost)(ArithmeticTermTowerBounds.increasing 768 G W)). }
   split;[apply GraftBudget.raw;exact(transitive _ _ _ _(RuleStorage.component ps 0 G)small)|].
   split;[apply GraftBudget.raw;exact(transitive _ _ _ _(RuleStorage.component ps 1 G)small)|exact tt]. }
 assert(rows:MeasuredGraft.written G(t 0)(t 1)[p;q](RuleGraph.kids RuleGraph.product z)).
 { split;[exact(and_left _ _ _(and_left _ _ _ dom))|]. split;[exact(and_left _ _ _(and_left _ _ _ fam))|exact tt]. }
 assert(heights:forall i k,nth_error [p;q]i=Some k->derives G(DepthView.below(t 18)(t 19)k(Succ h))).
 { intros [|[|i]] k hit;[| |destruct i;discriminate];injection hit as <-.
   - apply(DepthView.put _ _ _ _ _ p(ArithmeticSuccessorDeductions.successor_monotone _ _ _(RuleStorage.component ps 0 G)) (and_left _ _ _(and_right _ _ _ dom))).
   - apply(DepthView.put _ _ _ _ _ q(ArithmeticSuccessorDeductions.successor_monotone _ _ _(RuleStorage.component ps 1 G)) (and_left _ _ _(and_right _ _ _ fam))). }
 pose(graft:=RuleGraph.construct G(Node.field W)(t 0)(t 1)(t 18)(t 19)RuleGraph.product z h[p;q] raw dim fit(lift 768 ltac:(lia))
   (transitive _ _ _ _(Node.room G W h cost)(lift 1024 ltac:(lia)))height_space(transitive _ _ _ _ cost above)
   raw_gd(eq_reflexivity _ _)eq_refl envs rows heights).
 pose(tree:=and_left _ _ _(and_right _ _ _ graft)). pose(depth:=and_right _ _ _(and_right _ _ _ graft)).
 pose(r:=FormationSites.product_source z p q A ah B bh).
 pose(d:=Domain.ready _ _ _ _ _ _ _ _ _ _ _ dom). pose(f:=Domain.ready _ _ _ _ _ _ _ _ _ _ _ fam).
 pose(tags0:=PhysicalWrites.source G(t 0)tags SubjectTags.product_case r(Agreement.tagger _ _ _ world)
   (Workspace.field _ _ _ _ _ 0 tree)
   (RuleStorage.state(and_left _ _ _ d)(and_left _ _ _(and_right _ _ _ d))(and_right _ _ _(and_right _ _ _ d)),
    RuleStorage.state(and_left _ _ _ f)(and_left _ _ _(and_right _ _ _ f))(and_right _ _ _(and_right _ _ _ f)))).
 pose(num:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _(lift 512 ltac:(lia))mid raw number).
 exact(FormationChoice.Select _ _ _ _ _ _ _ _ _ rank SubjectTags.zero_sort(Succ h)
  (and_intro _ _ _ tree(and_intro _ _ _ num tags0))depth(transitive _ _ _ _ high within)).
Qed.
Print Assumptions at_children.
