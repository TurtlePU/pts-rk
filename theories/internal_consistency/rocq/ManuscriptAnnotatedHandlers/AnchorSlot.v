(** Extract a physical signed child and the induction hypothesis for that
    very proof number. Each endpoint occurrence keeps its own classifier. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptSignedAnchor Require Entry Walk.
From ManuscriptAnnotatedHandlers Require Slot.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptWholePair Require Children.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticCallCongruence ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticSuccessorDeductions ArithmeticInductionSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds ArithmeticEquality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Lemma funded G e c j (w:Fold.world G e)
 (use:derives G(Imp(Le c(t e 20))(Query.task e c j))):derives G(Query.task e c j).
Proof.
 apply Query.put;intros J f m v fits req.
 pose(entry:=Agreement.entry _ _ _(Fold.trace _ _ w)). pose(frame:=and_left _ _ _ entry).
 pose(fee:=Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _(and_right _ _ _ frame)))).
 pose(cap:=and_left _ _ _(and_right _ _ _(and_right _ _ _ req))).
 pose proof(m _ use)as go;change (derives J(Imp(Le(rn f c)(rn f(t e 20)))(rename_formula f(Query.task e c j))))in go;rewrite Slot.task_ren in go.
 eapply(ManuscriptAnnotatedEquality.Query.read J(act f e)(rn f c)(rn f j)v);[exact(imp_elim _ _ _ go(transitive _ _ _ _ cap(m _ fee)))|exact fits|exact req].
Qed.
Theorem open_child G e c j r cs js i Z (w:Fold.world G e)(ih:derives G(Walk.history e c))
 (located:derives G(Entry.position(t e)c))(bound:le G c(t e 20))
 (shape:derives G(Eq(pair_term j(pair_term r cs))c))(ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes js]))
 (idx:i<length js)
 (use:forall J f,mv G J f->forall p,le J(Succ p)(rn f c)->
  derives J(Entry.position(t(act f e))p)->
  derives J(tr(act f e)p(rn f(nth i js Zero)))->
  derives J(Query.task(act f e)p(rn f(nth i js Zero)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(TagInductionChildren.open_list (length js) _ _ _ _ js _ eq_refl (Fold.old _ _ w)ls).
 intros J f m ps len seq kids. pose(row:=kids i idx).
 pose proof(m _ shape)as outer;cbn [rename_formula]in outer;rewrite !ArithmeticCallSyntax.pair_rename in outer.
 assert(strict:le J(Succ(nth i ps Zero))(rn f c)).
 { eapply right_equality;[exact outer|]. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;
    eapply right_equality;[exact seq|apply RuleStorage.component]|].
   eapply transitive;[apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 pose proof(m _ located)as site;unfold Entry.position in site;rewrite PhysicalOccurrence.occurs_ren in site.
 pose(all:=ArithmeticCallCongruence.pair_equal J _ _ _ _ (eq_reflexivity J(rn f j))
    (ArithmeticCallCongruence.pair_equal J _ _ _ _ (eq_reflexivity J(rn f r))seq)).
 pose(node:=ArithmeticEquality.transitivity _ _ _ _ all outer).
 pose(recode:=eq_subst J (rn f c) _ (And(PhysicalOccurrence.occurs(shift_term(rn f(t e 20)))(shift_term(rn f(t e 8)))(Var 0))
   (Le(Var 0)(shift_term(rn f(t e 20))))) (ArithmeticEquality.symmetry _ _ _ node)).
 unfold inst in recode;cbn [subst_formula]in recode;rewrite !PhysicalOccurrence.occurs_sub,!instantiate_shift_term in recode.
 pose(visible:=recode(and_intro _ _ _ site(m _ bound))).
 pose(forest:=Children.right _ _ _ _ _(Children.right _ _ _ _ _(and_left _ _ _ visible,and_right _ _ _ visible))).
 pose(hit:=Children.member J _ _ ps i ltac:(lia) forest).
 pose proof(m _ ih)as past;unfold Walk.history in past;rewrite before_rename,ArithmeticSourcePremiseInduction.property_rename in past.
 exact(use J f m _ strict hit row(Walk.child J(act f e)(rn f c)_ _ past strict row hit)).
Qed.
Print Assumptions funded.
Print Assumptions open_child.
