(** Original rule 6 on a live cut/weak request. Both children use their
    physical source slots and inherit the actual destination context. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticOffsetShiftProgram.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutFrames CutSpine CutPlan CutBranches CutState CutClause RuleGraph.
From ManuscriptCutScope Require Board.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedFrame Require Frame Across.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedApplication Require Payment Ports Issued Replay Packed Weak Site Select.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tag:=RuleGraph.application.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma selected_plan G mode e v s a ps w tape base g m A B fn arg h
 (D:Site.data G mode e w a tape(v 3)(v 6)base g)
 (ready:derives G(CutState.ready Frame.rel mode e v s))(step:derives G(Eq(Succ h)s))
 (fits:forall i,i<19->derives G(Le(w i)(e 0)))
 (children:CutPlan.source_children G e v ps(RuleGraph.kids tag a))
 (sel:Replay.selected G mode e w a(v 3)m A B fn arg):CutPlan.plan G Frame.rel mode e v s tag a ps.
Proof.
 pose(gd:=Replay.guard _ _ _ _ _ _ _ _ _ _ _ sel).
 pose(source:=Site.depth D(Replay.source_depth _ _ _ _ _ _ _ _ _ _ _ sel)).
 pose(num:=Board.original_number G false (Ports.fresh w m A B fn arg)(e 5)(e 6)gd).
 pose(geom:=Site.geo D);pose(setup:=Site.setup D);pose(bill:=Site.fees D).
 assert(wb:derives G(Le(e 1)(e 7)))by part geom.
 assert(eq:derives G(Eq(e 5)(e 0)))by(apply ArithmeticEquality.symmetry;part geom).
 pose(room:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ setup)))).
 pose(fee:=right_equality _ _ _ _ eq room).
 pose(less:=transitive _ _ _ _ wb(transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G(e 7))fee)).
 eapply(Replay.plan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ sel step less(Site.trace D)).
 - intros i hi;apply fits;lia.
 - eapply Payment.tape;[exact(Site.trace D)|exact(Depth.crossings source)|exact wb|part bill].
 - exact num.
 - exact(Site.context_at D m num).
 - exact fee.
 - exact children.
 - intros c j y issued;exact(Issued.port _ _ _ _ _ _ _ _ _ ready setup eq less issued).
Qed.
Theorem at_layout G mode e v s a ps w tape base g Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (ready:derives G(CutState.ready Frame.rel mode e v s))(roots:derives G(Original.data e base g))
 (fees:derives G(Site.bill e))(fits:forall i,i<19->derives G(Le(w i)(e 0)))
 (trace:derives G(CutFrames.traces mode e w tape(v 6)))
 (syntax:derives G(CutFrames.syntax mode e w(RuleGraph.label tag a)(v 3)))
 (valid:derives G(Frame.valid e(w 2)(w 3)))(guard:derives G(RuleGraph.guard(e 1)(e 2)tag a))
 (children:CutPlan.source_children G e v ps(RuleGraph.kids tag a))
 (use:forall J f,mv G J f->CutPlan.plan J Frame.rel mode(act f e)(act f v)(rn f s)tag(act f a)(map(rn f)ps)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(D:=Site.Data G mode e w a tape(v 3)(v 6)base g setup geo roots fees
 (and_intro _ _ _ (and_intro _ _ _ trace syntax)valid)guard(Weak.product_bound G e v ps a children)).
 pose(packet:=Select.at_layout _ _ _ _ _ _ _ _ _ _ D).
 eapply(Replay.start G Frame.rel mode e v s a ps Z ready children);intros J f h mv0 pred kids.
 pose(next:=Site.move _ _ _ _ _ _ _ _ _ _ _ _ mv0 D).
 pose proof(mv0 _ packet)as pkt;rewrite Packed.result_ren in pkt.
 eapply(Packed.read _ _ _ _ _ _ _ (Site.tip next)pkt);intros K u m n A B fn arg selected.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K (fun i=>u(f i))).
 - intros F pr;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply m,mv0,pr.
 - apply(Across.twice _ _ _ _ _ _ false _ _ f u).
   eapply selected_plan;[exact(Site.move _ _ _ _ _ _ _ _ _ _ _ _ m next)|
   exact(CutBranches.moved _ _ _ _ _ _ _ _ m(CutBranches.moved _ _ _ _ _ _ _ _ mv0 ready))|exact(m _ pred)| | |exact selected].
   + intros i hi;exact(m _ (mv0 _ (fits i hi))).
   + rewrite <-CutClause.kids_ren;exact(CutPlan.children_move _ _ _ _ _ _ _ m kids).
Qed.
Print Assumptions at_layout.
