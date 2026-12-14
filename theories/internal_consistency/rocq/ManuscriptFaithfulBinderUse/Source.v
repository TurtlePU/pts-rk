(** Keep the actual first child, the other child codes, and the original
    binder rule together while opening the domain tag packet. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticCallSyntax
 ArithmeticTypedSourceApplicationRules.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph MeasuredGraft CutClause.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Extension.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptDomainChoice Require Domain.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation old t op := (fact (t 21) (Succ (t 20)) op).

Record data G k t tags a c tail := Node {
 world : Agreement.trace G t tags;
 parent : derives G (old t Tree [Binders.parent k a c tail;RuleGraph.label (Binders.rule k) a]);
 location : derives G (PhysicalOccurrence.occurs (t 20) (t 8) (Binders.parent k a c tail));
 guard : derives G (RuleGraph.guard (t 20) (t 21) (Binders.rule k) a);
 domain : derives G (old t Tree [c;Physical.declaration (Binders.frame k a)])
}.
Arguments world {_ _ _ _ _ _ _} _.
Arguments parent {_ _ _ _ _ _ _} _.
Arguments location {_ _ _ _ _ _ _} _.
Arguments guard {_ _ _ _ _ _ _} _.
Arguments domain {_ _ _ _ _ _ _} _.

Definition chosen G k t tags a c full mask := derives G (Domain.rows t tags
 (a 0) (a 1) (a 4) (Binders.dom_grade k a) c full mask (Binders.dom_value k a)).

Lemma parent_ren k a c tail f : rn f (Binders.parent k a c tail) =
 Binders.parent k (act f a) (rn f c) (map (rn f) tail).
Proof.
  unfold Binders.parent, RuleGraph.digit, MeasuredGraft.digit, GraftBudget.node.
  rewrite !ArithmeticCallSyntax.pair_rename, ArithmeticTypedSourceApplicationRules.codes_rename,
    CutClause.label_ren, CutClause.key_ren. reflexivity.
Qed.

Lemma move G J f k t tags a c tail (m : mv G J f) (s : data G k t tags a c tail) :
 data J k (act f t) (rn f tags) (act f a) (rn f c) (map (rn f) tail).
Proof.
  constructor.
  - exact (Grade.trace_move _ _ _ _ _ m (world s)).
  - pose proof (m _ (parent s)) as p. rewrite fact_rename in p.
    cbn [map] in p. rewrite parent_ren, CutClause.label_ren in p. exact p.
  - pose proof (m _ (location s)) as o. rewrite PhysicalOccurrence.occurs_ren, parent_ren in o. exact o.
  - pose proof (m _ (guard s)) as h. rewrite Envelope.guard_ren in h. exact h.
  - pose proof (m _ (domain s)) as d. rewrite fact_rename in d. cbn [map] in d.
    rewrite Extension.decl_ren in d. destruct k; exact d.
Qed.

Theorem choose G k t tags a c tail Z (s : data G k t tags a c tail)
 (use : forall J f, mv G J f -> forall full mask,
    data J k (act f t) (rn f tags) (act f a) (rn f c) (map (rn f) tail) ->
    chosen J k (act f t) (rn f tags) (act f a) (rn f c) full mask ->
    derives J (rename_formula f Z)) : derives G Z.
Proof.
  pose (cap := Binders.hcap G t k a c tail (Agreement.entry _ _ _ (world s)) (parent s) (location s)).
  pose (paid := transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G (Succ c) c) cap).
  eapply (Domain.at_extend G t tags (Binders.frame k a) c Z (world s) (domain s)
    (Binders.guard _ _ _ _ _ (guard s)) paid).
  intros J f m full mask saved. apply (use J f m full mask (move _ _ _ _ _ _ _ _ _ m s)).
  destruct k; exact saved.
Qed.
Print Assumptions choose.
