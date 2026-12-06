(** Interface shared by the two signed binder consumers. The right endpoint
    of physical equality child 1 has a measured typing in the left extension.
    The independent occurrence is under the right extension. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Fold Query.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSignedAnchor Require Entry.
From ManuscriptShiftInduction Require Emit.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From ManuscriptMeasuredRules Require Generic.
From ManuscriptFormationGraph Require CutClause.
From ManuscriptAnnotatedHandlers Require Visits.
From ManuscriptFinalMidpoint Require Midpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticContextInsertionSyntax
 ArithmeticTypedSourceApplicationRules ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation rn:=rename_term.
Definition subject (product:bool)(a:env):=if product then a 7 else a 8.
Definition left (product:bool)(a:env):=if product then a 6 else a 7.
Definition classifier (product:bool)(a:env):=if product then unary TSort(a 9) else a 6.
Definition keys:=Intake.list0.
Definition root b a p q u:=RuleGraph.digit(Fields.op b)a(keys b p q u).
Definition loc e c:=Entry.position(t e)c.
Definition inputs G (b:bool)(e a:env)p q u:=let c:=root b a p q u in
 (Fold.world G e *
  derives G(RuleGraph.guard(e 0)(e 1)(Fields.op b)a) *
  derives G(Le c(t e 8)) * derives G(loc e c) *
  (forall i,i<length(keys b p q u)->
   derives G(loc e(nth i(keys b p q u)Zero)) *
   derives G(fact(e 1)(Succ(e 0))Tree[nth i(keys b p q u)Zero;nth i(RuleGraph.kids(Fields.op b)a)Zero])))%type.

Definition service:=forall b G e a p q u oldFull newFull, inputs G b e a p q u ->
 forall (old:Agreement.occurrence G(t e)(e 2)(a 3)(ext(a 1)(a 4))(subject b a)oldFull)
 (changed:Agreement.occurrence G(t e)(e 2)(a 3)(ext(a 1)(a 5))(subject b a)newFull),
 derives G(Eq(Agreement.classifier _ _ _ _ _ _ _ old)(classifier b a))->
 derives G(Le(Agreement.height _ _ _ _ _ _ _ old)q)->
 derives G(Eq oldFull newFull).

Lemma root_ren b a p q u f:rn f(root b a p q u)=
 root b(act f a)(rn f p)(rn f q)(rn f u).
Proof. unfold root;rewrite Emit.digit_ren;destruct b;reflexivity. Qed.
Lemma subject_ren b a f:rn f(subject b a)=subject b(act f a).
Proof. destruct b;reflexivity. Qed.
Lemma left_ren b a f:rn f(left b a)=left b(act f a).
Proof. destruct b;reflexivity. Qed.
Lemma classifier_ren b a f:rn f(classifier b a)=classifier b(act f a).
Proof. destruct b;[apply ArithmeticArgumentPruning.unary_rename|reflexivity]. Qed.
Lemma move G J f b e a p q u (m:mv G J f)(data:inputs G b e a p q u):
 inputs J b(act f e)(act f a)(rn f p)(rn f q)(rn f u).
Proof.
 destruct data as [[[[w gd] cap] pos] kids].
 split;[split;[split;[split|]|]|].
 - exact(Fold.move _ _ _ _ m w).
 - pose proof(m _ gd)as g;rewrite Generic.guards in g;exact g.
 - pose proof(m _ cap)as h;cbn [rename_formula]in h;rewrite root_ren in h;exact h.
 - pose proof(m _ pos)as h;unfold loc,Entry.position in h;rewrite PhysicalOccurrence.occurs_ren,root_ren in h;exact h.
 - intros i bound. assert(idx:i<length(keys b p q u))by(destruct b;exact bound). destruct(kids i idx)as [there tr]. split.
   + pose proof(m _ there)as h;unfold loc,Entry.position in h;rewrite PhysicalOccurrence.occurs_ren in h.
     destruct b;destruct i as [|[|[|i]]];cbn [keys Intake.list0 length]in bound;try lia;exact h.
   + pose proof(m _ tr)as h;rewrite fact_rename in h;cbn [map]in h.
     rewrite <-(TagInductionChildren.mapped_nth f (RuleGraph.kids(Fields.op b)a) i),CutClause.kids_ren in h.
     destruct b;destruct i as [|[|[|i]]];cbn [keys Intake.list0 length]in bound;try lia;exact h.
Qed.
Print Assumptions move.
