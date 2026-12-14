(** Write the abstraction, then use its exact key as the application operator.
    The two outer pair cells of the beta proof pay both successors. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticPairDeductions ArithmeticSuccessorDeductions
 ArithmeticCallBounds ArithmeticModelCarrier ArithmeticCallEnvelope ArithmeticTermTowerBounds.
From ManuscriptMeasuredBeta Require Rows.
From ManuscriptFormationGraph Require MeasuredGraft GraftBudget RuleGraph CutCollect MeasuredRow.
From ManuscriptFormationOperator Require Tiles Carriers.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationHeight Require Original DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation clock ps := (codes ps).
Lemma two_levels G a ps :
 le G (Succ (Succ (clock ps))) (RuleGraph.digit RuleGraph.beta a ps).
Proof.
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticPairDeductions.right_bound|
 apply ArithmeticPairDeductions.right_bound].
Qed.

Theorem measured G W R S H K (a:env) p f t u
 (ps:=[p;f;t;u])(c:=Rows.root a p f t u)(B:=Board.b W)(Q:=Board.Q W c)(V:=Board.V W c)
 (src:derives G(model W R(Succ W)))
 (bank:derives G(CutCollect.available(Tiles.frame W R c S H K)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))(four:derives G(Rows.ports W R a p f t u)):
 derives G(MeasuredRow.pack Q S V H(Rows.left a)c).
Proof.
 pose(dst:=and_left _ _ _ bank). pose(rest:=and_right _ _ _ bank).
 pose(dim:=and_left _ _ _ rest). pose(limits:=and_right _ _ _ rest).
 pose(fee:=and_left _ _ _ limits). pose(more:=and_right _ _ _ limits).
 pose(height_room:=and_left _ _ _ more). pose(last:=and_right _ _ _ more).
 pose(bQ:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G B)fee).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 pose(wQ:=transitive _ _ _ _ wb bQ).
 pose(move:=fun j k (r:derives G(row W R Tree[k;j]))=>
   ArithmeticModelCarrier.original_fact G W Q R S Tree[k;j] wQ src dst r).
 pose(l:=Rows.locals G W R a guard).
 pose(sc:=Rows.scopes G W R Q S a src dst
   (transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 G W B wb) fee) guard).
 pose(guards:=Rows.guards G Q S a (Carriers.guards _ _ _ _ _ _ _ src dst wQ guard) sc).
 pose(domain:=and_left _ _ _ four). pose(family:=and_left _ _ _(and_right _ _ _ four)).
 pose(body:=and_left _ _ _(and_right _ _ _(and_right _ _ _ four))).
 pose(arg:=and_right _ _ _(and_right _ _ _(and_right _ _ _ four))).
 pose(below:=two_levels G a ps).
 pose(fixed:=fun h (pay:le G(Succ h)c)=>MeasuredGraft.fixed G(Workspace.price B)Q c h
  (and_left _ _ _ last)pay(and_right _ _ _ last)).
 pose(f0:=fixed(clock ps)(ArithmeticCallBounds.forget_successor _ _ _ below)).
 pose(f1:=fixed(Succ(clock ps))below).
 pose(head:=fun j k (r:derives G(row W R Tree[k;j]))=>
   GraftBudget.raw G(Workspace.price B)(clock ps)k
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 r)
     (transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G B)))).
 assert(child:forall i j k, nth_error ps i=Some k -> derives G(row W R Tree[k;j]) ->
   derives G(DepthView.below V H k(Succ(clock ps)))).
 { intros i j k pos row0. pose(h:=ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ dst dim height_room(move _ _ row0)).
   apply(DepthView.put _ _ _ _ _ k);[|exact h].
   apply ArithmeticSuccessorDeductions.successor_monotone.
   rewrite <- (nth_error_nth ps i Zero pos). apply RuleStorage.component. }
 pose(lam_regs:=Rows.lambda a).
 assert(lambda_depths:forall i k,nth_error [p;f;t] i=Some k ->
   derives G(DepthView.below V H k(Succ(clock ps)))).
 { intros [|[|[|i]]] k E;cbn in E;try discriminate;try (destruct i;discriminate);inversion E;subst;
   first[exact(child 0 _ _ eq_refl domain)|exact(child 1 _ _ eq_refl family)|exact(child 2 _ _ eq_refl body)]. }
 pose(lam:=RuleGraph.construct G B Q S V H RuleGraph.abstraction lam_regs (clock ps)[p;f;t]
   dst dim(fst l)fee(fst f0)height_room(snd f0)(fst guards)(eq_reflexivity _ _)eq_refl
   (head _ _ domain,(head _ _ family,(head _ _ body,tt)))
   (move _ _ domain,(move _ _ family,(move _ _ body,tt)))lambda_depths).
 pose(code:=RuleGraph.digit RuleGraph.abstraction lam_regs [p;f;t]).
 assert(app_depths:forall i k,nth_error [code;u] i=Some k ->
   derives G(DepthView.below V H k(Succ(Succ(clock ps))))).
 { intros [|[|i]] k E;try (destruct i;discriminate);injection E as E;subst k.
   - apply(DepthView.put _ _ _ _ _ (Succ(clock ps))(reflexive _ _)(and_right _ _ _(and_right _ _ _ lam))).
   - apply(DepthView.put _ _ _ _ _ u);[|exact(ManuscriptFormationHeight.Original.from_tree _ _ _ _ _ _ _ dst dim height_room(move _ _ arg))].
     apply successor_right,ArithmeticSuccessorDeductions.successor_monotone.
     exact(RuleStorage.component ps 3 G). }
 pose(arg_price:=GraftBudget.raw G(Workspace.price B)(Succ(clock ps))u
   (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 arg)
    (transitive _ _ _ _ wb(ArithmeticTermTowerBounds.increasing 256 G B)))).
 pose(app:=RuleGraph.construct G B Q S V H RuleGraph.application (Rows.app a)(Succ(clock ps))[code;u]
   dst dim(snd l)fee(fst f1)height_room(snd f1)(snd guards)(eq_reflexivity _ _)eq_refl
   (and_left _ _ _ lam,(arg_price,tt))
   (and_left _ _ _(and_right _ _ _ lam),(move _ _ arg,tt))app_depths).
 exact(MeasuredRow.put _ _ _ _ _ _ _ _ _ (and_left _ _ _(and_right _ _ _ app))(and_right _ _ _(and_right _ _ _ app))below).
Qed.
Print Assumptions measured.
