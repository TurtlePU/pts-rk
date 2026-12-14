(** Write original application using the two particular smaller children.
    The public port data can also install a strengthened request predicate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTypedSourceApplicationRules
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutCodomain CutRequests RuleGraph CutClause.
From ManuscriptFundedApplication Require Payment Ports.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation node:=RuleGraph.application.
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation image mode e w:=(CutSpine.act_term mode e(w 5)(w 4)).
Local Abbreviation rel:=(CutCodomain.relation CutFrames.opened).
Local Abbreviation rn:=rename_term.
Record selected G mode e w (a:env) Y m A B f u:Type:={
 source_depth:derives G(Eq(a 0)(w 0));
 source_context:derives G(Eq(a 1)(w 1));
 target_label:derives G(Eq(RuleGraph.label node(Ports.fresh w m A B f u))Y);
 limits:Workspace.small G(Ports.fresh w m A B f u)(e 7);
 guard:derives G(RuleGraph.guard(e 5)(e 6)node(Ports.fresh w m A B f u));
 operator_image:derives G(image mode e w(a 6)f);
 product_image:derives G(image mode e w(binary TPi(a 4)(a 5))(binary TPi A B));
 operand_image:derives G(image mode e w(a 7)u);
 domain_image:derives G(image mode e w(a 4)A)
}.
Definition port_builder G req mode e v tape:=forall c j y,
 Ports.issued G mode e v tape c j y->CutBranches.port G req mode e v c j y.
Theorem plan G req mode e v s a ps w tape m A B f u h
 (found:selected G mode e w a(v 3)m A B f u)
 (edge:derives G(Eq(Succ h)s))(less:derives G(Le(e 1)(e 0)))
 (prefix:derives G(CutFrames.traces mode e w tape(v 6)))
 (room:forall i,i<13->derives G(Le(w i)(e 0)))(paid:derives G(Le tape(e 0)))
 (nrow:derives G(row e Natural[w 2;m]))(ctx:derives G(row e Context[m;w 3]))
 (fee:derives G(Le(Workspace.price(e 7))(e 0)))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids node a))(install:port_builder G req mode e v tape):
 CutPlan.plan G req mode e v s node a ps.
Proof.
 destruct found as [d D name size gd fn prod arg dom].
 refine(CutPlan.Replay _ _ _ _ _ _ _ _ _ (Ports.fresh w m A B f u)h edge name size gd (eq_reflexivity _ _) _).
 intros i j idx;apply install.
 exact(Ports.both _ mode e v w a tape ps m A B f u d D less prefix room paid nrow ctx size fee rows fn prod arg dom i j idx).
Qed.
Definition old_ports G mode e v s tape
 (state:derives G(CutState.ready rel mode e v s))(setup:derives G(CutBranches.setup e))
 (same:derives G(Eq(e 5)(e 0)))(less:derives G(Le(e 1)(e 0))):port_builder G rel mode e v tape:=
 fun c j y=>Ports.original G mode e v s tape c j y state setup same less.
Theorem start G req mode e v s a ps Z
 (ready:derives G(CutState.ready req mode e v s))
 (rows:CutPlan.source_children G e v ps(RuleGraph.kids node a))
 (use:forall J f h,mv G J f->derives J(Eq(Succ h)(rn f s))->
 CutPlan.source_children J(act f e)(act f v)(map(rn f)ps)(RuleGraph.kids node(act f a))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(edge:=snd(rows 0 ltac:(cbn;lia))).
 eapply(Payment.open_clock _ _ _ (Payment.clock _ _ _ _ _ _ _ ready edge));intros J f h m pred.
 apply(use J f h m pred);rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m rows).
Qed.
Print Assumptions plan.
Print Assumptions start.
