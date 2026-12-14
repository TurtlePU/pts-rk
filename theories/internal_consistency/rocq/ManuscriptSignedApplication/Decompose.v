(** Invert a chosen endpoint without fixing its type or its typing proof.
    The two child occurrences are tied to the same parent tagger row. *)
From Stdlib Require Import List.
From ManuscriptSignedApplication Require Parts Occurrence Site.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptGeneratedComparison Require ApplicationStep.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation t:=Query.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation ap:=(binary TApp).
Definition data e d D f u X (w:env):=And(Site.loose e d D f(w 0)(w 1)(w 2)(w 3))
 (And(Site.loose e d D u(w 4)(w 5)(w 6)(w 7))(Eq(ap(w 2)(w 6))X)).
Lemma moved e d D f u X w k:rename_formula k(data e d D f u X w)=
 data(act k e)(rn k d)(rn k D)(rn k f)(rn k u)(rn k X)(act k w).
Proof. unfold data;cbn [rename_formula];rewrite !Site.moved,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma aligned G e d D s d' D' s' X p T l h
 (source:derives G(Query.side(t e)(e 2)d D s X p T l h))
 (depth:derives G(Eq d d'))(ctx:derives G(Eq D D'))(subject:derives G(Eq s s')):
 derives G(Query.side(t e)(e 2)d' D' s' X p T l h).
Proof. apply and_intro;[exact(ApplicationStep.aligned _ _ _ _ _ _ _ _ _ _ _(and_left _ _ _ source)depth ctx subject)|exact(and_right _ _ _ source)]. Qed.
Theorem open_side G e d D f u X p T l h Z(world:Fold.world G e)
 (site:derives G(Query.side(t e)(e 2)d D(ap f u)X p T l h))
 (use:forall J k,mv G J k->forall w,derives J(data(act k e)(rn k d)(rn k D)(rn k f)(rn k u)(rn k X)w)->
 derives J(rename_formula k Z)):derives G Z.
Proof.
 pose(root:=Fold.trace _ _ world). pose(fixed:=and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ root))).
 pose(parts:=ManuscriptSignedApplication.Occurrence.from_tree G (t e 0)(t e 1)(e 2)p d D f u T X l(t e 18)(t e 19)h(t e 8)
  (Resources.original _ _ fixed)(Agreement.tagger _ _ _ root)(Resources.depth _ _ fixed)
  (and_left _ _ _ site)(and_left _ _ _(and_right _ _ _ site))
  (and_left _ _ _(and_right _ _ _(and_right _ _ _ site)))(and_right _ _ _(and_right _ _ _(and_right _ _ _ site)))).
 eapply(ManuscriptSignedApplication.Parts.read _ _ _ parts);intros J k m w physical;exact(use _ _ m w physical).
Qed.
Print Assumptions open_side.
