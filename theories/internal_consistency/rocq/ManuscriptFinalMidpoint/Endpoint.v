(** Rule 10 on an occurrence in the original root. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedHandlers Require Slot Select Visits Transitivity.
From ManuscriptFinalMidpoint Require Midpoint.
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
Lemma carry G W root c b (eq:derives G(Eq b c))(occur:derives G(pos W root c)):derives G(pos W root b).
Proof.
 pose(use:=eq_subst G c b(pos(shift_term W)(shift_term root)(Var 0))(ArithmeticEquality.symmetry _ _ _ eq)).
 unfold inst in use;rewrite !PhysicalOccurrence.occurs_sub,!ArithmeticEquality.instantiate_shift_term in use;exact(use occur).
Qed.
Lemma first_child G W root j r cs c ps (root0:derives G(Eq(pair_term j(pair_term r cs))c))
 (seq:derives G(Eq(codes ps)cs))(len:length ps=2)(occ:derives G(pos W root c))(fit:le G c W):
 derives G(pos W root(nth 0 ps Zero)).
Proof.
 pose(head:=Children.right _ _ _ _ _ (carry _ _ _ _ _ root0 occ,
   left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ root0)fit)).
 pose(tail:=Children.right _ _ _ _ _ head).
 exact(Children.member _ _ _ _ 0 ltac:(rewrite len;lia)(carry _ _ _ _ _ seq(fst tail),
   left_equality _ _ _ _(ArithmeticEquality.symmetry _ _ _ seq)(snd tail))).
Qed.
Theorem at_site G e v c d C s m r Y Z p q (w:Fold.world G e)
 (lhs:Visits.leg G e c d C s m Y p)(rhs:Visits.leg G e c d C m r Z q)
 (ask:Select.site G e v c d C s r)(occ:derives G(pos(t e 20)(t e 8)p)):derives G(Query.output e v).
Proof.
 eapply(Transitivity.from_site _ _ _ _ _ _ _ _ _ _ _ _ _ w lhs rhs ask).
 intro go. destruct lhs as [cut tree ih],ask as [num cap mark rw sw L R].
 eapply(Midpoint.tagged _ _ _ _ _ _ _ _ w(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _ cut)cap)
   (Midpoint.physical _ _ _ _ _ _ _ _ w tree occ)).
 intros J f mv x o _ _;exact(go J f mv x o).
Qed.
Theorem rule10 G e c a cs(w:Fold.world G e)(past:derives G(Fold.history e c))
 (root:derives G(Eq(pair_term(RuleGraph.label k a)(pair_term(RuleGraph.key k a)cs))c))
 (ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes(RuleGraph.kids k a)]))
 (occ:derives G(pos(t e 20)(t e 8)c)):derives G(Query.task e c(RuleGraph.label k a)).
Proof.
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
 pose(ww:=Fold.move _ _ _ _ u w).
 pose(left:=Visits.Leg J(act f e)(rn f c)(rn f(a 0))(rn f(a 1))(rn f(a 4))(rn f(a 5))(rn f(a 7))_
  (strict 0)l(Fold.child J(act f e)(rn f c)_ _ prior(strict 0)l)).
 pose(right:=Visits.Leg J(act f e)(rn f c)(rn f(a 0))(rn f(a 1))(rn f(a 5))(rn f(a 6))(rn f(a 7))_
  (strict 1)r(Fold.child J(act f e)(rn f c)_ _ prior(strict 1)r)).
 apply Query.put;intros I g move v fit req;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in req.
 pose(site:=Select.from_query _ _ _ _ _ _ _ _ _ req).
 pose(entry:=Agreement.entry _ _ _ (Fold.trace _ _ (Fold.move _ _ _ _ move ww))).
 pose(maximum:=Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _(and_left _ _ _ entry))))).
 eapply(at_site _ _ _ _ _ _ _ _ _ _ _ _ _ (Fold.move _ _ _ _ move ww)
  (Visits.move _ _ _ _ _ _ _ _ _ _ _ move left)(Visits.move _ _ _ _ _ _ _ _ _ _ _ move right)site).
 pose proof(move _ parent)as key;cbn [rename_formula]in key;rewrite !ArithmeticCallSyntax.pair_rename in key.
 pose proof(move _ encoded)as ser;cbn [rename_formula]in ser;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in ser.
 pose proof(move _ (u _ occ))as hit;rewrite !PhysicalOccurrence.occurs_ren in hit.
 rewrite <-(TagInductionChildren.mapped_nth g ps 0).
 exact(first_child _ _ _ _ _ _ _ (map(rn g)ps)key ser ltac:(rewrite map_length;exact len)hit
   (transitive _ _ _ _(Select.cap _ _ _ _ _ _ _ _ site)maximum)).
Qed.
Print Assumptions rule10.
