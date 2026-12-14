(** Graft at exactly the two ranks in the original product guard, keeping both
    measured children and the tag of their actual parent. *)
From Stdlib Require Import List Lia.
From ManuscriptProductInversion Require Leaf.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptMeasuredBinder Require Node Projection Bank.
From ManuscriptFormationGraph Require RuleGraph GraftBudget MeasuredGraft.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationOperator Require Carriers Side.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceTyping Require FormationSites PhysicalWrites.
From ManuscriptArithmeticDecoration Require SubjectTags Storage RuleStorage TagPackets.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticModelCarrier ArithmeticTypedSourceTreeViews
 ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace. Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend). Local Abbreviation U:=(unary TSort).
Local Abbreviation occ G e d D s x:=(Agreement.occurrence G(t e)(e 2)d D s x).
Definition dom (a:env):=tj(a 0)(a 1)(a 4)(U(a 6)).
Definition fam (a:env):=tj(a 3)(ext(a 1)(a 4))(a 5)(U(a 7)).
Definition subj (a:env):=pi(a 4)(a 5).
Lemma dom_ren a f:rn f(dom a)=dom(act f a). Proof. unfold dom;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Lemma fam_ren a f:rn f(fam a)=fam(act f a). Proof. unfold fam;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Record view G(e a:env) X A B:Type:=View{
 domain:occ G e(a 0)(a 1)(a 4)A;
 family:occ G e(a 3)(ext(a 1)(a 4))(a 5)B;
 wire:derives G(Eq(TypingProgram.prod(a 6)(a 7)A B)X)
}.
Theorem write G e a z cap p h A l q k B m X (w:Fold.world G e)
 (zq:le G(Bank.width z)(t e 0))(old:le G(e 0)z)
 (pay:le G(Succ cap)z)(clock:le G(Succ cap)(t e 8))
 (small:Workspace.small G a(e 0))(gd:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.product a))
 (dn:derives G(fact(e 1)(Succ(e 0))Natural[a 0;a 2]))
 (L:derives G(Leaf.row e(dom a)z cap p h A l))(R:derives G(Leaf.row e(fam a)z cap q k B m))
 (independent:occ G e(a 0)(a 1)(subj a)X):view G e a X A B.
Proof.
 pose(trace:=Fold.trace _ _ w). pose(entry:=Agreement.entry _ _ _ trace).
 pose(resources:=and_left _ _ _(and_right _ _ _ entry)).
 pose(raw:=Resources.original _ _ resources). pose(dim:=Resources.depth _ _ resources).
 assert(height_space:le G(Workspace.price(t e 0))(t e 18))by(do 7 eapply and_right;exact entry).
 pose(zfit:=transitive _ _ _ _ (Node.low G z)zq).
 pose(copy:=transitive _ _ _ _ old zfit).
 pose(wg:=Carriers.guards _ _ _ _ _ _ _ (Fold.old _ _ w) raw copy gd).
 pose(num:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ copy (Fold.old _ _ w)raw dn).
 pose(field:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)(ArithmeticTermTowerBounds.increasing 256 G(Workspace.price z))).
 pose(allow:=transitive _ _ _ _ (Node.fee G z)zq).
 pose(above:=transitive _ _ _ _ (Node.room G z cap pay)zq).
 pose(tr1:=and_left _ _ _ L);pose(tr2:=and_left _ _ _ R).
 pose(dm1:=and_left _ _ _(and_right _ _ _ L));pose(dm2:=and_left _ _ _(and_right _ _ _ R)).
 pose(lef:=and_right _ _ _(and_right _ _ _ L));pose(rig:=and_right _ _ _(and_right _ _ _ R)).
 pose(pfit:=and_left _ _ _ lef);pose(qfit:=and_left _ _ _ rig).
 pose(hh:=and_left _ _ _(and_right _ _ _ lef));pose(kk:=and_left _ _ _(and_right _ _ _ rig)).
 pose(ltag:=and_right _ _ _(and_right _ _ _ lef));pose(rtag:=and_right _ _ _(and_right _ _ _ rig)).
 pose(low:=ArithmeticCallBounds.forget_successor _ _ _ clock).
 pose(left:=Agreement.Occurrence G(t e)(e 2)(a 0)(a 1)(a 4)A p(U(a 6))l h tr1(and_left _ _ _ ltag)dm1(transitive _ _ _ _ hh low)).
 pose(right:=Agreement.Occurrence G(t e)(e 2)(a 3)(ext(a 1)(a 4))(a 5)B q(U(a 7))m k tr2(and_left _ _ _ rtag)dm2(transitive _ _ _ _ kk low)).
 refine(View G e a X A B left right _).
 assert(fit:ArithmeticCallEnvelope.field_envelopes G(GraftBudget.budget(Workspace.price(Node.field z))cap)[p;q]).
 { pose(top:=transitive _ _ _ _ field(ArithmeticTermTowerBounds.increasing 256 G(Node.field z))).
   split;[apply GraftBudget.raw;exact(transitive _ _ _ _ pfit top)|split;[apply GraftBudget.raw;exact(transitive _ _ _ _ qfit top)|exact tt]]. }
 assert(heights:forall i j,nth_error[p;q]i=Some j->derives G(DepthView.below(t e 18)(t e 19)j(Succ cap))).
 { intros [|[|i]] j hit;[| |destruct i;discriminate];injection hit as <-.
   - exact(DepthView.put _ _ _ _ _ h(ArithmeticSuccessorDeductions.successor_monotone _ _ _ hh)dm1).
   - exact(DepthView.put _ _ _ _ _ k(ArithmeticSuccessorDeductions.successor_monotone _ _ _ kk)dm2). }
 pose(graft:=RuleGraph.construct G(Node.field z)(t e 0)(t e 1)(t e 18)(t e 19) RuleGraph.product a cap[p;q]raw dim
   (fun i=>transitive _ _ _ _ (small i)(transitive _ _ _ _ old field))allow above height_space
   (transitive _ _ _ _ pay zfit)wg(eq_reflexivity _ _)eq_refl fit(tr1,(tr2,tt))heights).
 pose(tree:=and_left _ _ _(and_right _ _ _ graft)). pose(depth:=and_right _ _ _(and_right _ _ _ graft)).
 pose(v:=FormationSites.product_source a p q A l B m).
 pose(tags:=PhysicalWrites.source G(t e 0)(e 2)SubjectTags.product_case v(Agreement.tagger _ _ _ trace)
  (Workspace.field _ _ _ _ _ 0 tree)
  (RuleStorage.state(and_left _ _ _ ltag)(and_left _ _ _(and_right _ _ _ ltag))(and_right _ _ _(and_right _ _ _ ltag)),
   RuleStorage.state(and_left _ _ _ rtag)(and_left _ _ _(and_right _ _ _ rtag))(and_right _ _ _(and_right _ _ _ rtag)))).
 pose(parent:=Agreement.Occurrence G(t e)(e 2)(a 0)(a 1)(subj a)(TypingProgram.prod(a 6)(a 7)A B)
  (RuleGraph.digit RuleGraph.product a[p;q])(U(a 11))SubjectTags.zero_sort(Succ cap)tree(and_left _ _ _ tags)depth clock).
 exact(Agreement.wires _ _ _ _ _ _ _ _ _ trace num parent independent).
Qed.
