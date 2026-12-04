(** Extract a physical signed child and the induction hypothesis for that
    very proof number. Each endpoint occurrence keeps its own classifier. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Fold Query Clock Client.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFinalConv Require Evidence.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticCallSyntax ArithmeticSuccessorDeductions ArithmeticInductionSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tr e p j:=(fact(e 1)(Succ(e 0))Tree[p;j]).
Lemma task_ren e c j f:rename_formula f(Query.task e c j)=Query.task(act f e)(rn f c)(rn f j).
Proof. rewrite <-Query.value,ArithmeticSourcePremiseInduction.result_rename,Query.value;reflexivity. Qed.
Lemma tree_ren G J f e p j(m:mv G J f)(row:derives G(tr e p j)):
 derives J(tr(act f e)(rn f p)(rn f j)).
Proof. pose proof(m _ row)as r;rewrite fact_rename in r;exact r. Qed.
Theorem open_child G e c j r cs js i Z (w:Fold.world G e)(ih:derives G(Fold.history e c))
 (shape:derives G(Eq(pair_term j(pair_term r cs))c))(ls:derives G(fact(e 1)(Succ(e 0))Children[cs;codes js]))
 (idx:i<length js)
 (use:forall J f,mv G J f->forall p,le J(Succ p)(rn f c)->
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
 pose proof(m _ ih)as past;unfold Fold.history in past;rewrite before_rename,ArithmeticSourcePremiseInduction.property_rename in past.
 exact(use J f m _ strict row(Fold.child J(act f e)(rn f c)_ _ past strict row)).
Qed.
Definition occurrence G e d C s A p T l h (side:derives G(Query.side(t e)(e 2)d C s A p T l h)):
 Agreement.occurrence G(t e)(e 2)d C s A.
Proof. exact(Agreement.Occurrence _ _ _ _ _ _ _ p T l h(and_left _ _ _ side)
 (and_left _ _ _(and_right _ _ _ side))(and_left _ _ _(and_right _ _ _(and_right _ _ _ side)))
 (and_right _ _ _(and_right _ _ _(and_right _ _ _ side)))). Defined.
Print Assumptions open_child.
