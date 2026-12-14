(** Prepare the three actual tag rows from the four physical source proofs.
    The input query may choose unrelated proof numbers for both endpoints. *)
From Stdlib Require Import List.
From ManuscriptFinalBeta Require Principal Inputs Room Selected.
From ManuscriptMeasuredBeta Require Rows Sides.
From ManuscriptAnnotatedEquality Require Clock Fold Query.
From ManuscriptAnnotatedHandlers Require Select.
From ManuscriptFormationGraph Require RuleGraph CutWalk.
From ManuscriptArithmeticDecoration Require TagInduction.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation tr:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation red:=SignedRows.redex.
Theorem from_ports G (e v a:env)d f b q (t:=tr e)(c:=Rows.root a d f b q)
 (w:Fold.world G e)(site:Select.site G e v c(a 0)(a 1)(red(a 4)(a 6)(a 7))(a 13))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.beta a))(four:derives G(Rows.ports(t 20)(t 21)a d f b q)):
 derives G(Query.output e v).
Proof.
 destruct site as [num cap mark rw sw lhs rhs]. pose(world:=Fold.trace _ _ w).
 pose(start:=Agreement.entry _ _ _ world). pose(init:=and_left _ _ _ start).
 pose(raw:=Resources.original _ _ (and_left _ _ _(and_right _ _ _ start))).
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 2442 G(t 20))(Room.source G t start)).
 pose(copy:=fun k j (row:derives G(fact(t 21)(Succ(t 20))Tree[k;j]))=>
   ArithmeticModelCarrier.original_fact _ _ _ _ _ Tree _ width(and_left _ _ _ init)raw row).
 pose(tag:=Agreement.tagger _ _ _ world).
 pose(D:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw tag(copy _ _ (and_left _ _ _ four))).
 pose(B:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw tag(copy _ _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ four))))).
 pose(U:=TagInduction.typing _ _ _ _ _ _ _ _ _ raw tag(copy _ _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ four))))).
 eapply(Inputs.three _ _ _ _ _ _ _ D B U);intros J g m A ma s ms u mu dom body arg.
 pose(w':=Fold.move _ _ _ _ m w). pose proof(m _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ four)as ch;rewrite Rows.ports_ren in ch.
 pose proof(m _ num)as dn;rewrite fact_rename in dn.
 pose proof(m _ mark)as at_c;rewrite Clock.mark_ren in at_c.
 pose proof(m _ cap)as ck;cbn [rename_formula]in ck;unfold c in ck,at_c;rewrite Sides.root_ren in ck,at_c.
 pose(left:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ m lhs);rewrite Selected.red_ren in left.
 unfold Query.output;rewrite Evidence.moved.
 exact(Principal.from_tags J(act g t)(rn g(e 2))(act g a)(rn g d)(rn g f)(rn g b)(rn g q)
   A ma s ms u mu(rn g(v 6))(rn g(v 7))(rn g(v 5))(rn g(v 16))(rn g(e 3))(rn g(e 4))(rn g(e 5))(rn g(e 6))
   (Fold.trace _ _ w')ck gd ch dom body arg dn left(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m rhs)
   (Fold.receiver _ _ w')(Fold.six _ _ w')at_c(m _ rw)(m _ sw)).
Qed.
Print Assumptions from_ports.
