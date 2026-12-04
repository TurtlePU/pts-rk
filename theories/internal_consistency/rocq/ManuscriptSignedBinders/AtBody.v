(** Recover the regularity witness for physical slot one, then apply just
    the equality of annotations across the two declarations. *)
From Stdlib Require Import List Lia.
From ManuscriptSignedBinders Require Transport.
From ManuscriptFinalMidpoint Require Midpoint.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptAnnotatedHandlers Require Visits Select.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptTaggedProduct Require Principal.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticBinaryConstructors
 ArithmeticTypedSourceApplicationRules ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Local Abbreviation occ G e d C s x:=(Agreement.occurrence G(t e)(e 2)d C s x).

Lemma retag G e d D s x y (old:occ G e d D s x)(same:derives G(Eq x y)):occ G e d D s y.
Proof.
 destruct old as [p T l h tr tag dim cap]. econstructor;[exact tr| |exact dim|exact cap].
 exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)same(eq_reflexivity _ _)tag).
Defined.

Theorem from_slot (sync:Transport.service) G b e a p q u y Z
 (data:Transport.inputs G b e a p q u)
 (changed:occ G e(a 3)(ext(a 1)(a 5))(Transport.subject b a)y)
 (use:forall J f,mv G J f->
  occ J(act f e)((act f a)3)(ext((act f a)1)((act f a)4))(Transport.subject b(act f a))(rn f y)->
  derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct data as [[[[w gd] cap] pos] kids].
 assert(idx:1<length(Transport.keys b p q u))by(destruct b;cbn;lia).
 destruct(kids 1 idx)as [there tr].
 assert(slot:nth 1(Transport.keys b p q u)Zero=q)by(destruct b;reflexivity).
 rewrite slot in there,tr.
 assert(judgment:nth 1(RuleGraph.kids(Fields.op b)a)Zero=
  ej(a 3)(ext(a 1)(a 4))(Transport.left b a)(Transport.subject b a)(Transport.classifier b a))
  by(destruct b;reflexivity).
 rewrite judgment in tr.
 pose(root:=Transport.root b a p q u).
 pose(strict:=Principal.strict G root (RuleGraph.label(Fields.op b)a)(RuleGraph.key(Fields.op b)a)
   (Transport.keys b p q u) 1 (eq_reflexivity _ root)).
 rewrite slot in strict.
 pose(meas:=Midpoint.physical _ _ _ _ _ _ _ _ w tr there).
 eapply(Midpoint.tagged _ _ _ _ _ _ _ _ w(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ strict)cap)meas).
 intros J f m x o class cost.
 destruct o as [key cls marks h tr0 tags dim paid]. cbn in class,cost.
 rewrite ArithmeticBinaryConstructors.binary_rename,Transport.subject_ren in tr0.
 pose(o:=Agreement.Occurrence _ _ _ _ _ _ _ key cls marks h tr0 tags dim paid).
 pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m changed)as target.
 rewrite ArithmeticBinaryConstructors.binary_rename,Transport.subject_ren in target.
 pose(data:=Transport.move _ _ _ _ _ _ _ _ _ m ((((w,gd),cap),pos),kids)).
 apply(use J f m). eapply retag;[exact o|].
 eapply(sync b J(act f e)(act f a)(rn f p)(rn f q)(rn f u)x(rn f y)data o target).
 - rewrite <-Transport.classifier_ren. exact class.
 - exact cost.
Qed.
Print Assumptions from_slot.
