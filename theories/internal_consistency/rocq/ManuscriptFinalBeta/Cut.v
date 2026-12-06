(** The cutoff-zero substitution between the physical children's full tags
    and the independently selected result is stored in the trace checker. *)
From Stdlib Require Import List.
From ManuscriptFinalBeta Require Rule11 Room Right Tags.
From ManuscriptMeasuredBeta Require Rows Sides.
From ManuscriptMeasuredBetaCut Require Physical.
From ManuscriptFullCutFunding Require Hardware Tables.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptShiftChoice Require Grade.
From ManuscriptCutOffset Require Allocate.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFundedBoard Require Board.
From ManuscriptFormationGraph Require RuleGraph CutCodomain CutWalk CutClause.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage TagPackets.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tag W H:=(SubjectTags.row(Storage.ceiling W)H).
Local Abbreviation rn:=rename_term.
Local Abbreviation ports:=ManuscriptMeasuredBeta.Rows.ports.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Section Site.
Context (G:list formula)(t:env)(tags:term)(a:env)(p0 p1 p2 q u lu b lb out:term).
Let W:=t 20. Let R:=t 21. Let c:=ManuscriptMeasuredBeta.Rows.root a p0 p1 p2 q.
Context (world:Agreement.trace G t tags)(cap:le G c(t 8))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))(four:derives G(ports W R a p0 p1 p2 q))
 (arg:derives G(tag(t 0)tags q u lu))(body:derives G(tag(t 0)tags p2 b lb))
 (right:Agreement.occurrence G t tags(a 0)(a 1)(a 13)out).

Theorem at_bank S H O K L P F (bank:Hardware.bank G W c S H O K L P F):
 derives G(row(t 0)(t 1)Substitute[Zero;u;b;out]).
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(init:=and_left _ _ _ entry). pose(raw:=and_left _ _ _ init).
 pose(root:=and_left _ _ _(and_right _ _ _ init)).
 pose(room:=Room.board G t c entry(transitive _ _ _ _ cap(Payment.within _ _ _ _ _ 0(and_right _ _ _ root)))cap).
 pose(e:=Rule11.window W R a c q S H O K L P F).
 pose(src:=ManuscriptFullCutFunding.Tables.source_tags _ _ _ _ _ _ _ _ _ _ _ _ _ _ bank).
 pose(three:=ManuscriptFullCutFunding.Tables.board _ _ _ _ _ _ _ _ _ _ _ _ _ _ bank).
 pose(observer:=ManuscriptFullCutFunding.Tables.observer _ _ _ _ _ _ _ _ _ _ _ _ _ _ bank).
 pose(target:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry))).
 assert(old_room:le G W(t 0))by(part room).
 pose(oldtag:=Agreement.tagger _ _ _ world).
 pose(arg0:=and_right _ _ _(and_right _ _ _(and_right _ _ _ four))).
 pose(body0:=and_left _ _ _(and_right _ _ _(and_right _ _ _ four))).
 pose(fam0:=and_left _ _ _(and_right _ _ _ four)).
 pose(arg_tag:=Tags.local _ _ _ _ _ _ _ _ _ _ _ _ _ raw src oldtag old_room arg0 arg).
 pose(body_tag:=Tags.local _ _ _ _ _ _ _ _ _ _ _ _ _ raw src oldtag old_room body0 body).
 pose(res:=Rule11.at_bank G W R c a p0 p1 p2 q S H O K L P F u lu b lb raw bank(eq_reflexivity _ _)guard fam0 body0 arg0 body_tag arg_tag).
 pose(nums:=and_left _ _ _(Physical.entry G W R c q a S H O guard)).
 pose(num:=ArithmeticModelCarrier.original_fact G W(t 0)R(t 1)Natural[a 0;a 2]old_room raw target(and_left _ _ _ nums)).
 pose(paid:=Physical.height G a p0 p1 p2 q c(eq_reflexivity _ _)).
 assert(qs:le G(e 5)(t 0))by(part room).
 assert(vs:le G(e 3)(t 18))by(part room).
 assert(fs:le G(e 25)(t 0))by(part room).
 pose(cut:=Right.align G t tags e(a 13)(a 12)(a 2)(CutCodomain.root_cost q p2)u b out world
   (and_left _ _ _ three)(and_left _ _ _(and_right _ _ _ three))qs vs(transitive _ _ _ _ paid cap)num res right).
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ fs observer target cut).
Qed.
End Site.

Theorem from_ports G t tags a p0 p1 p2 q u lu b lb out
 (W:=t 20)(R:=t 21)(c:=ManuscriptMeasuredBeta.Rows.root a p0 p1 p2 q)
 (world:Agreement.trace G t tags)(cap:le G c(t 8))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))(four:derives G(ports W R a p0 p1 p2 q))
 (arg:derives G(tag(t 0)tags q u lu))(body:derives G(tag(t 0)tags p2 b lb))
 (right:Agreement.occurrence G t tags(a 0)(a 1)(a 13)out):
 derives G(row(t 0)(t 1)Substitute[Zero;u;b;out]).
Proof.
 eapply(ManuscriptFullCutFunding.Tables.open_tables G(Board.Q W c)(Board.V W c)(Board.U W)
   (Storage.ceiling W)(Storage.ceiling(Board.Q W c))(Hardware.width W c)).
 intros J f m S H O K L P F bank.
 unfold Board.U in bank;rewrite !TagPackets.ceiling_ren,Board.q_ren,Board.v_ren,Allocate.images_ren,Hardware.width_ren in bank.
 pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ four)as ch;rewrite ManuscriptMeasuredBeta.Rows.ports_ren in ch.
 pose proof(m _ arg)as A;pose proof(m _ body)as B;unfold tag,SubjectTags.row in A,B;rewrite fact_rename in A,B;cbn [map rename_term]in A,B;rewrite TagPackets.ceiling_ren in A,B.
 pose proof(m _ cap)as ck;cbn [rename_formula]in ck.
 unfold c in ck,bank;rewrite Sides.root_ren in ck,bank.
 rewrite fact_rename. eapply(at_bank J(act f t)(rn f tags)(act f a)(rn f p0)(rn f p1)(rn f p2)(rn f q)
  (rn f u)(rn f lu)(rn f b)(rn f lb)(rn f out)(Grade.trace_move _ _ _ _ _ m world)ck gd ch A B
  (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m right) S H O K L P F bank).
Qed.
Print Assumptions from_ports.
