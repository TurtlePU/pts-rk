(** The local source service needed by the two-child handler is a measured
    occurrence of the middle subject of the first literal signed child. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select Visits.
From ManuscriptAnnotatedEquality Require Fold Query Clock.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptFinalConv Require Evidence.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticCallBounds ArithmeticInductionSyntax
 ArithmeticSourcePremiseInduction ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticCallSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Definition supply G e d C m Z:=forall J f,mv G J f->forall B,
 Agreement.occurrence J(t(act f e))(rn f(e 2))(rn f d)(rn f C)(rn f m)B->derives J(rename_formula f Z).
Definition midpoint:=forall G e p d C s m T n Z,Fold.world G e->derives G(tr e p(ej d C s m T))->
 le G p(t e 8)->derives G(fact(t e 1)(Succ(t e 0))Natural[d;n])->supply G e d C m Z->derives G Z.
Theorem from_site G e v c d C s m r Y Z p q (world:Fold.world G e)
 (lhs:Visits.leg G e c d C s m Y p)(rhs:Visits.leg G e c d C m r Z q)
 (site:Select.site G e v c d C s r)
 (middle:supply G e d C m(Query.output e v)->derives G(Query.output e v)):derives G(Query.output e v).
Proof.
 destruct site as [num cap mark rw sw L R]. apply middle;intros J f u B M.
 unfold Query.output;rewrite Evidence.moved. pose proof(u _ num)as dn;rewrite fact_rename in dn.
 pose proof(u _ mark)as stage;rewrite Clock.mark_ren in stage.
 eapply(Visits.at_three J(act f e)(rn f c)(rn f d)(rn f C)(rn f s)(rn f m)(rn f r)(rn f Y)(rn f Z)(rn f p)(rn f q)(rn f(v 5))(rn f(v 6))B(rn f(v 7))(rn f(v 16)));[exact(Fold.move _ _ _ _ u world)|exact(Visits.move _ _ _ _ _ _ _ _ _ _ _ u lhs)|
   exact(Visits.move _ _ _ _ _ _ _ _ _ _ _ u rhs)|exact dn|exact(u _ cap)|exact stage|exact(u _ rw)|exact(u _ sw)|
   exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ u L)|exact M|exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ u R)].
Qed.
Lemma on_legs (middle:midpoint)G e c d C s m r T p q(w:Fold.world G e)
 (lhs:Visits.leg G e c d C s m T p)(rhs:Visits.leg G e c d C m r T q):derives G(Query.task e c(ej d C s r T)).
Proof.
 apply Query.put;intros J f u v fit req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 pose(l:=Visits.move _ _ _ _ _ _ _ _ _ _ _ u lhs). pose(r0:=Visits.move _ _ _ _ _ _ _ _ _ _ _ u rhs).
 pose(w0:=Fold.move _ _ _ _ u w). pose(site:=Select.from_query _ _ _ _ _ _ _ _ _ req).
 eapply(from_site _ _ _ _ _ _ _ _ _ _ _ _ _ w0 l r0 site).
 intros use;destruct l as [cut tree ih],site as [num cap mark rw sw L R].
 exact(middle J _ _ _ _ _ _ _ _ _ w0 tree(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ cut)cap)num use).
Qed.
Theorem branch (middle:midpoint):Fold.branch RuleGraph.transitivity_rule.
Proof.
 intros G e c a cs w past root ls guard tests.
 set(k:=RuleGraph.transitivity_rule).
 eapply(TagInductionChildren.open_list 2 G(e 0)(e 1)cs(RuleGraph.kids k a) _ eq_refl (Fold.old _ _ w)ls).
 intros J f u ps len encoded rows.
 pose proof(u _ root)as parent;cbn [rename_formula]in parent;rewrite !ArithmeticCallSyntax.pair_rename in parent.
 assert(strict:forall i,le J(Succ(nth i ps Zero))(rn f c)).
 { intros i;eapply right_equality;[exact parent|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
   eapply right_equality;[exact encoded|apply RuleStorage.component]|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 pose proof(u _ past)as prior;unfold Fold.history in prior;rewrite before_rename,ArithmeticSourcePremiseInduction.property_rename in prior.
 pose proof(rows 0 ltac:(lia))as l;pose proof(rows 1 ltac:(lia))as r.
 change(derives J(tr(act f e)(nth 0 ps Zero)(rn f(ej(a 0)(a 1)(a 4)(a 5)(a 7)))))in l.
 change(derives J(tr(act f e)(nth 1 ps Zero)(rn f(ej(a 0)(a 1)(a 5)(a 6)(a 7)))))in r.
 rewrite ArithmeticTypedSourceApplicationRules.ej_rename in l,r.
 change(derives J(rename_formula f(Query.task e c(ej(a 0)(a 1)(a 4)(a 6)(a 7))))).
 rewrite Slot.task_ren,ArithmeticTypedSourceApplicationRules.ej_rename.
 eapply(on_legs middle _ (act f e) _ _ _ _ (rn f(a 5)) _ _ (nth 0 ps Zero)(nth 1 ps Zero)(Fold.move _ _ _ _ u w)).
 - constructor;[exact(strict 0)|exact l|exact(Fold.child J(act f e)(rn f c)_ _ prior(strict 0)l)].
 - constructor;[exact(strict 1)|exact r|exact(Fold.child J(act f e)(rn f c)_ _ prior(strict 1)r)].
Qed.
Print Assumptions from_site.
Print Assumptions branch.
