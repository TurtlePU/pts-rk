(** Write the exact abstraction and application keys on the fixed trace.
    Their measured height uses the original four children. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require Room.
From ManuscriptMeasuredBeta Require Rows Redex.
From ManuscriptFullCutFunding Require Hardware.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationGraph Require Children MeasuredGraft GraftBudget RuleGraph.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationHeight Require Original DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticDigitBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition lam a d f b:=RuleGraph.digit RuleGraph.abstraction(Rows.lambda a)[d;f;b].
Definition app a d f b u:=RuleGraph.digit RuleGraph.application(Rows.app a)[lam a d f b;u].
Definition height d f b u:=Succ(Succ(codes[d;f;b;u])).
Record fields G (t:env) a d f b u:=Fields{
 abstraction_room:le G(lam a d f b)(t 0);
 application_row:derives G(row(t 0)(t 1)Tree[app a d f b u;Rows.left a]);
 measured:derives G(Depth.tree(t 18)(t 19)(app a d f b u)(height d f b u));
 paid:le G(height d f b u)(t 8)
}.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem write G (t:env) tags a d f b u (W:=t 20)(R:=t 21)(ps:=[d;f;b;u])(c:=Rows.root a d f b u)
 (world:Agreement.trace G t tags)(cap:le G c(t 8))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))(four:derives G(Rows.ports W R a d f b u)):
 fields G t a d f b u.
Proof.
 pose(start:=Agreement.entry _ _ _ world). pose(env:=and_left _ _ _(and_right _ _ _ start)).
 pose(raw:=Resources.original _ _ env). pose(dim:=Resources.depth _ _ env).
 pose(init:=and_left _ _ _ start). pose(src:=and_left _ _ _ init).
 pose(pt:=and_left _ _ _(and_right _ _ _ init)).
 pose(cW:=transitive _ _ _ _ cap(Payment.within _ _ _ _ _ 0(and_right _ _ _ pt))).
 pose(window:=Room.board G t c start cW cap). pose(B:=Board.b W). pose(l:=Rows.locals G W R a guard).
 assert(wq:le G W(t 0))by(part window).
 assert(Qfit:le G(Board.Q W c)(t 0))by(part window).
 assert(height_space:le G(Workspace.price(t 0))(t 18))by(part start).
 pose(fee:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 1280 2442 ltac:(lia) G W)(Room.source _ _ start)).
 assert(f0:le G(Workspace.price B)(t 0))by(unfold B,Board.b,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;exact fee).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(sc:=Rows.scopes G W R(t 0)(t 1)a src raw(transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ wb)f0)guard).
 pose(guards:=Rows.guards G(t 0)(t 1)a(Carriers.guards _ _ _ _ _ _ _ src raw wq guard)sc).
 pose(copy:=fun k j (r:derives G(row W R Tree[k;j]))=>ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ wq src raw r).
 pose(below:=Redex.two_levels G a ps).
 assert(funded:le G(GraftBudget.limit(Workspace.price B)c)(t 0)).
 { eapply transitive;[|exact Qfit];eapply transitive;apply ArithmeticDigitBounds.extend_left. }
 pose(fixed:=fun h (pay:le G(Succ h)c)=>MeasuredGraft.fixed G(Workspace.price B)(t 0)c h(transitive _ _ _ _ cW wq)pay funded).
 pose(first:=fixed(codes ps)(ArithmeticCallBounds.forget_successor _ _ _ below)).
 pose(last:=fixed(Succ(codes ps))below).
 pose(head:=fun k j (r:derives G(row W R Tree[k;j]))=>GraftBudget.raw G(Workspace.price B)(codes ps)k
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 r)(transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G B)))).
 assert(child:forall i j k,nth_error ps i=Some k->derives G(row W R Tree[k;j])->derives G(DepthView.below(t 18)(t 19)k(Succ(codes ps)))).
 { intros i j k idx tr;apply(DepthView.put _ _ _ _ _ k);[|exact(ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ raw dim height_space(copy _ _ tr))].
   apply ArithmeticSuccessorDeductions.successor_monotone;rewrite <-(nth_error_nth ps i Zero idx);apply RuleStorage.component. }
 pose(dom:=and_left _ _ _ four). pose(fam:=and_left _ _ _(and_right _ _ _ four)).
 pose(body:=and_left _ _ _(and_right _ _ _(and_right _ _ _ four))). pose(arg:=and_right _ _ _(and_right _ _ _(and_right _ _ _ four))).
 assert(kids:forall i k,nth_error [d;f;b] i=Some k->derives G(DepthView.below(t 18)(t 19)k(Succ(codes ps)))).
 { intros [|[|[|i]]] k idx;cbn in idx;try discriminate;try(destruct i;discriminate);inversion idx;subst;
   first[exact(child 0 _ _ eq_refl dom)|exact(child 1 _ _ eq_refl fam)|exact(child 2 _ _ eq_refl body)]. }
 pose(op:=RuleGraph.construct G B(t 0)(t 1)(t 18)(t 19)RuleGraph.abstraction(Rows.lambda a)(codes ps)[d;f;b]
   raw dim(fst l)f0(fst first)height_space(snd first)(fst guards)(eq_reflexivity _ _)eq_refl
   (head _ _ dom,(head _ _ fam,(head _ _ body,tt)))(copy _ _ dom,(copy _ _ fam,(copy _ _ body,tt)))kids).
 pose(fn:=and_left _ _ _(and_right _ _ _ op)).
 assert(next:forall i k,nth_error [lam a d f b;u] i=Some k->derives G(DepthView.below(t 18)(t 19)k(Succ(Succ(codes ps))))).
 { intros [|[|i]] k idx;try(destruct i;discriminate);injection idx as idx;subst k.
   - apply(DepthView.put _ _ _ _ _ (Succ(codes ps))(reflexive _ _)(and_right _ _ _(and_right _ _ _ op))).
   - eapply Children.below_mono;[exact(child 3 _ _ eq_refl arg)|apply successor_right,reflexive]. }
 pose(arg_price:=GraftBudget.raw G(Workspace.price B)(Succ(codes ps))u(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 arg)
    (transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G B)))).
 pose(top:=RuleGraph.construct G B(t 0)(t 1)(t 18)(t 19)RuleGraph.application(Rows.app a)(Succ(codes ps))[lam a d f b;u]
   raw dim(snd l)f0(fst last)height_space(snd last)(snd guards)(eq_reflexivity _ _)eq_refl
   (and_left _ _ _ op,(arg_price,tt))(fn,(copy _ _ arg,tt))next).
 exact(Fields _ _ _ _ _ _ _ (Payment.within _ _ _ _ _ 0 fn)(and_left _ _ _(and_right _ _ _ top))
  (and_right _ _ _(and_right _ _ _ top))(transitive _ _ _ _ below cap)).
Qed.
Print Assumptions write.
