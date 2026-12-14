(** Compare the observed beta contractum with an independent typing of the
    same original term, allowing both classifiers to be arbitrary. *)
From Stdlib Require Import List.
From ManuscriptFullCutApplication Require Choices Compare.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptFullCutRoot Require Answer.
From ManuscriptMeasuredBetaCut Require Live.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptShiftChoice Require Grade.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R:=(fact R(Succ W)).
Theorem align G t tags e y T n cap u b out
 (world:Agreement.trace G t tags)
 (raw:derives G(model(e 5)(e 6)(Succ(e 5))))(height:derives G(Depth.model(e 3)(e 4)))
 (ws:le G(e 5)(t 0))(vs:le G(e 3)(t 18))(clock:le G cap(t 8))
 (dn:derives G(row(t 0)(t 1)Natural[e 12;n]))
 (result:derives G(ManuscriptFullCutRoot.Answer.result e(Live.after e y T)cap u b))
 (chosen:Agreement.occurrence G t tags(e 12)(e 13)y out):
 derives G(ManuscriptFullCutObserver.Schema.cut e Zero u b out).
Proof.
 eapply(ManuscriptFullCutRoot.Answer.read _ _ _ _ _ _ _ result);intros J f m p ht x marks rows edge.
 pose(tr:=Grade.trace_move _ _ _ _ _ m world).
 pose(side:=Choices.occurrence_move _ _ _ _ _ _ _ _ _ m chosen).
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose proof(m _ height)as md;rewrite Depth.model_ren in md.
 pose proof(m _ dn)as num;rewrite fact_rename in num.
 unfold Live.after in rows;rewrite ArithmeticTypedSourceTreeViews.tj_rename in rows.
 pose(occ:=Compare.occurrence _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tr dst md(m _ ws)(m _ vs)(m _ clock)rows).
 pose(same:=Agreement.wires _ _ _ _ _ _ _ _ _ tr num occ side).
 unfold ManuscriptFullCutObserver.Schema.cut;rewrite fact_rename.
 exact(ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
   (eq_reflexivity _ _)(eq_reflexivity _ _)same edge).
Qed.
Print Assumptions align.
