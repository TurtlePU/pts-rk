(** The visible redex and the hidden dependent family are selected in
    separate computations. A common original model identifies their lifts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticShiftEnvelopes ArithmeticModelCarrier ArithmeticShiftOutputScope ArithmeticDomainSyntax.
From ManuscriptCutScope Require Board Rows Tip.
From ManuscriptFormationGraph Require RuleGraph CutAppGuards.
From ManuscriptArithmeticPass Require Workspace PassFunding.
From ManuscriptFundedBeta Require Sources Site Redex Visible Cut.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Definition bank b H:env:=fun i=>match i with 5=>b|_=>H end.
Theorem from_board G(e w a:env)m dm S T A B l H Z
 (hidden:Rows.result G true(e 1)(e 7)a(w 5)(w 4)m S T A B l)
 (old:derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a))(raw:derives G(model(e 1)(e 2)(Succ(e 1))))
 (out:derives G(model(e 7)H(Succ(e 7))))(actual:derives G(model(e 5)(e 6)(Succ(e 5))))
 (small:le G(it 409(e 1))(e 7))(large:le G(it 256(e 7))(e 5))
 (num:derives G(row(e 5)(e 6)Natural[w 2;m]))(ctx:derives G(row(e 5)(e 6)Context[m;w 3]))
 (succ:derives G(row(e 5)(e 6)Natural[dm;Succ m]))
 (images:derives G(Visible.cuts(e 5)(e 6)(w 5)(w 4)a(w 16)(w 17)(w 18)))
 (use:Site.use G true e w a m dm Z):derives G Z.
Proof.
 pose(vis:=Visible.recover _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw out actual(Rows.source hidden)small old(Rows.depth hidden)(Rows.cutoff hidden)(Rows.scope hidden)images).
 pose(sb:=transitive _ _ _ _ (Rows.included _ _)(Rows.paid hidden)).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs(Rows.paid hidden)(Rows.target hidden)out).
 pose(operand:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ sb (Rows.source hidden)out(Rows.scope hidden)).
 pose(dh:=Rows.depth hidden);pose(ih:=Rows.cutoff hidden).
 pose(guard:=Board.guards_copy G true a _ _ _ _ (Rows.source hidden)out sb(Rows.guard hidden)).
 pose(raise:=copy _ _ (Rows.lift hidden));pose(fam:=copy _ _ (Rows.family hidden)).
 assert(sh:le G(ArithmeticShiftEnvelopes.limit(Board.width(e 1)))(e 7)).
 { pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticShiftEnvelopes.limit(Board.width(Var 0)))G (fun _=>e 1)(e 1)(fun _=>reflexive _ _))as bill.
   rewrite ArithmeticShiftEnvelopes.limit_subst,Board.width_sub in bill.
   eapply transitive;[exact bill|];eapply transitive;[|exact small];apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 pose(lsc:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ m Zero(w 4)l(Rows.source hidden)out sh(zero _ _)(Rows.scope hidden)raise).
 eapply(Redex.read _ true(bank(e 7)H)(w 5)(w 4)(a 4)(a 6)(a 7)(w 16)Z out(and_left _ _ _ vis)).
 intros J f A' s u l' mv shape raised dom body arg.
 apply(use J f A'(rn f B)s u l' mv).
 pose proof(mv _ out)as oo;pose proof(mv _ actual)as qq;rewrite model_rename in oo,qq.
 pose proof(mv _ large)as fee;cbn [rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose proof(mv _ guard)as gd;rewrite (Tip.guard_ren true (e 7) H a f) in gd.
 eapply(Cut.install J(act f e)(act f w)(act f a)(rn f m)(rn f dm)(rn f H) A'(rn f B)s u l'(rn f l) oo qq fee gd (mv _ dh)(mv _ ih));
 [ | | | | |exact raised| |exact dom| |exact body|exact arg| | |exact shape].
 all:let get h:=let r:=fresh in pose proof(mv _ h)as r;rewrite fact_rename in r;exact r in
 first[get num|get ctx|get succ|get operand|get lsc|get raise|get fam|get(and_left _ _ _(and_right _ _ _ vis))|get(and_right _ _ _(and_right _ _ _ vis))].
Qed.
Print Assumptions from_board.
