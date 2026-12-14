(** Specialize the signed comparison to the two physical product-equality
    children. Both source services are independent of signed deduction. *)
From Stdlib Require Import List.
From ManuscriptSignedBinders Require Selection Transport.
From ManuscriptProductShapes Require Shape.
From ManuscriptProductDriver Require Driver.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptFinalConv Require Evidence.
From ManuscriptSignedAnchor Require Walk.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFullCutApplication Require Choices.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation inp G e a p q:=(Transport.inputs G true e a p q Zero).
Definition funding:=forall G(e a:env)p q Z,inp G e a p q->
 (forall J f,mv G J f->forall lo,le J(rn f(e 0))lo->le J(it 8140 lo)(rn f(t e 0))->
 ManuscriptBinderSources.Intake.physical J(rn f(e 0))(rn f(e 1))lo true(ManuscriptBinderSources.Fields.regs true(act f a)(rn f(a 13))(rn f(a 12)))(rn f p)(rn f q)Zero->
 derives J(rename_formula f Z))->derives G Z.
Local Ltac carry m h:=
 let v:=fresh in pose proof(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m h)as v;
 rewrite ArithmeticBinaryConstructors.binary_rename in v;exact v.
Theorem consume (fund:funding)(invert:Shape.producer)(sync:Transport.service):Driver.use.
Proof.
 intros G e a p q n z X Y data head binder domain family L R.
 pose(F:=Selection.Frame G e a p q n z data head binder domain family).
 eapply(fund G e a p q _ data);intros J f m lo low high physical;rewrite Evidence.moved.
 pose(F1:=Selection.move _ _ _ _ _ _ _ _ _ m F).
 destruct(Selection.source _ _ _ _ _ _ _ F1)as [[[[world guard] cap] site] slots].
 assert(P:Agreement.occurrence J(t(act f e))(rn f(e 2))(rn f(a 0))(rn f(a 1))
   (binary TPi(rn f(a 4))(rn f(a 6)))(rn f X))by(carry m L).
 assert(Q:Agreement.occurrence J(t(act f e))(rn f(e 2))(rn f(a 0))(rn f(a 1))
   (binary TPi(rn f(a 5))(rn f(a 7)))(rn f Y))by(carry m R).
 eapply(invert J(act f e)(act f a)(rn f p)(rn f q)lo(rn f X)(rn f Y)_ world guard cap low high physical P Q).
 intros I g u parts;rewrite Evidence.moved.
 eapply(Selection.product sync I(act g(act f e))(act g(act f a))_ _ _ _ _ _
   (Selection.move _ _ _ _ _ _ _ _ _ u F1));[carry u P|carry u Q|exact parts].
Qed.
Theorem at_services (fund:funding)(inversion:Shape.producer)(sync:Transport.service):
 Walk.branch RuleGraph.product_eq.
Proof. exact(Driver.rule(consume fund inversion sync)). Qed.
Print Assumptions at_services.
