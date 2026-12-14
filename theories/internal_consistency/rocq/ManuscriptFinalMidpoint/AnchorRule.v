(** Rule 10 on an occurrence in the original root. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select Visits Transitivity.
From ManuscriptFinalMidpoint Require Endpoint.
From ManuscriptSignedAnchor Require Entry Walk.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptWholePair Require Children.
From ManuscriptObservationCost Require Payment.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticInductionSyntax
 ArithmeticSourcePremiseInduction ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Local Abbreviation pos:=PhysicalOccurrence.occurs.
Local Abbreviation k:=RuleGraph.transitivity_rule.
Lemma child_position G W root j r cs c ps i (root0:derives G(Eq(pair_term j(pair_term r cs))c))
 (seq:derives G(Eq(codes ps)cs))(lim:i<length ps)(occ:derives G(pos W root c))(fit:le G c W):
 derives G(pos W root(nth i ps Zero)).
Proof.
 pose(head:=Children.right _ _ _ _ _ (Endpoint.carry _ _ _ _ _ root0 occ,
   left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ root0)fit)).
 pose(tail:=Children.right _ _ _ _ _ head).
 exact(Children.member _ _ _ _ i lim(Endpoint.carry _ _ _ _ _ seq(fst tail),
   left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ seq)(snd tail))).
Qed.
Theorem rule10 : Walk.branch RuleGraph.transitivity_rule.
Proof.
 intros G e c a cs w past occ root ls guard tests.
 eapply(TagInductionChildren.open_list 2 G(e 0)(e 1)cs(RuleGraph.kids k a) _ eq_refl (Fold.old _ _ w)ls).
 intros J f u ps len encoded rows.
 pose proof(u _ root)as parent;cbn [rename_formula]in parent;rewrite !ArithmeticCallSyntax.pair_rename in parent.
 assert(strict:forall i,le J(Succ(nth i ps Zero))(rn f c)).
 { intros i;eapply right_equality;[exact parent|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
   eapply right_equality;[exact encoded|apply RuleStorage.component]|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 pose proof(u _ past)as prior;unfold Walk.history in prior;rewrite before_rename,ArithmeticSourcePremiseInduction.property_rename in prior.
 pose proof(rows 0 ltac:(lia))as l;pose proof(rows 1 ltac:(lia))as r.
 change(derives J(tr(act f e)(nth 0 ps Zero)(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 7)))))in l.
 change(derives J(tr(act f e)(nth 1 ps Zero)(rn f(ej(a 0)(a 1)(a 5)(a 6)(a 7)))))in r.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in l,r.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 4)(a 6)(a 7))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 pose(ww:=Fold.move _ _ _ _ u w).
 apply Query.put;intros I g move v fit req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 pose(site:=Select.from_query _ _ _ _ _ _ _ _ _ req).
 pose(w2:=Fold.move _ _ _ _ move ww).
 pose(entry:=Agreement.entry _ _ _ (Fold.trace _ _ w2)).
 pose(maximum:=Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))))).
 pose proof(move _ parent)as key;cbn [rename_formula]in key;rewrite !ArithmeticCallSyntax.pair_rename in key.
 pose proof(move _ encoded)as ser;cbn [rename_formula]in ser;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in ser.
 pose proof(move _ (u _ occ))as hit;unfold Entry.position in hit;rewrite !PhysicalOccurrence.occurs_ren in hit.
 assert(loc:forall i,i<2->derives I(pos(t(act g(act f e))20)(t(act g(act f e))8)(rn g(nth i ps Zero)))).
 { intros i inside;rewrite <-(TagInductionChildren.mapped_nth g ps i).
   exact(child_position _ _ _ _ _ _ _ (map(rn g)ps)i key ser ltac:(rewrite length_map,len;exact inside)hit
    (transitive _ _ _ _(Select.cap _ _ _ _ _ _ _ _ site)maximum)). }
 pose proof(move _ prior)as past2;rewrite before_rename,ArithmeticSourcePremiseInduction.property_rename in past2.
 pose proof(Slot.tree_ren _ _ _ _ _ _ move l)as l2;pose proof(Slot.tree_ren _ _ _ _ _ _ move r)as r2;
   rewrite ArithmeticTypedSourceApplicationRules.ej_rename in l2,r2.
 pose(lpos:=loc 0 ltac:(lia)). pose(rpos:=loc 1 ltac:(lia)).
 pose(left:=Walk.child I(act g(act f e))(rn g(rn f c))_ _ past2(move _ (strict 0))l2 lpos).
 pose(right:=Walk.child I(act g(act f e))(rn g(rn f c))_ _ past2(move _ (strict 1))r2 rpos).
 pose(lhs:=Visits.Leg _ _ _ _ _ _ _ _ _ (move _ (strict 0))l2 left).
 pose(rhs:=Visits.Leg _ _ _ _ _ _ _ _ _ (move _ (strict 1))r2 right).
 exact(ManuscriptFinalMidpoint.Endpoint.at_site _ _ _ _ _ _ _ _ _ _ _ _ _ w2 lhs rhs site lpos).
Qed.
Print Assumptions rule10.
