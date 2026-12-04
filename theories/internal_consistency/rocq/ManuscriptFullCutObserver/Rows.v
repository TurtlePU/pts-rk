(** The actual replay occurrences.  The strict inequality pays the successor
    cutoff at a binder using the original parent's serialized proof key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticCallArguments ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause CutPlan.
From ManuscriptArithmeticDecoration Require SubjectTags TagInduction.
From ManuscriptSourceSix Require TaggerView.
From ManuscriptShiftNodes Require Node Physical Children.
From ManuscriptShiftInduction Require Emit SiteRows Selected.
From ManuscriptShiftHandler Require Slots.
From ManuscriptFullCutObserver Require Schema Read.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation sl:=CutPlan.at_slot.
Local Abbreviation kids_of op a:=(RuleGraph.kids(TaggedReplay.instruction op)a).
Local Abbreviation row W R c j:=(fact R(Succ W)Tree[c;j]).
Definition data (e:env)c j p y:=And(row(e 1)(e 2)c j)(And(row(e 5)(e 6)p y)
 (Selected.link ManuscriptFullCutObserver.Schema.K e c j p y)).
Definition all_rows G e op a b ps qs:=forall i,In i(TagInduction.selected op)->
 derives G(data e(sl ps i)(sl(kids_of op a)i)(sl qs i)(sl(kids_of op b)i)).
Lemma collect G e v op a b ps qs (size:length ps=kids op)
 (old:CutPlan.source_children G e v ps(kids_of op a))
 (new:MeasuredGraft.written G(e 5)(e 6)qs(kids_of op b))
 (links:Emit.children G ManuscriptFullCutObserver.Schema.K e(TaggedReplay.instruction op)a b ps qs):all_rows G e op a b ps qs.
Proof.
 intros i chosen;pose(inside:=Slots.selected_index _ _ chosen).
 assert(oa:i<length(kids_of op a))by(now rewrite Slots.length_kids).
 assert(ob:i<length(kids_of op b))by(now rewrite Slots.length_kids).
 exact(and_intro _ _ _ (fst(old i oa))(and_intro _ _ _ (SiteRows.written _ _ _ _ _ i ob new)
 (links i _ (nth_error_nth' _ Zero ob)))).
Qed.
Lemma move G J f e op a b ps qs(m:mv G J f)(rows:all_rows G e op a b ps qs):
 all_rows J(act f e)op(act f a)(act f b)(map(rn f)ps)(map(rn f)qs).
Proof.
 intros i hit;pose proof(m _ (rows i hit))as h;unfold data in h|-*;cbn[rename_formula]in h;
 rewrite !fact_rename,Selected.link_ren in h;cbn[map rename_term]in h;
 rewrite !CutPlan.slot_ren,!CutClause.kids_ren in h;exact h.
Qed.
Print Assumptions collect.
