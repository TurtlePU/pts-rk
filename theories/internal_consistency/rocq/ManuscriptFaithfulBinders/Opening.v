(** The measured shift charges the sum of the declaration height and the
    older formation height to the surrounding product or abstraction. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticDigitBounds.
From ManuscriptFaithfulFlexible Require Stage.
From ManuscriptFaithfulExtension Require Site Bindings.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Extension.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptShiftFunding Require Price.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptFormedBinder Require FormationChoice Agreement.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation raw q R:=(model q R(Succ q)).
Definition ceiling c:=Add(Succ c)c.

Record frame G (t:env) tags (a:env) c:Type:=Frame {
 world:Agreement.trace G t tags;
 guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.extend a);
 declaration:derives G(fact(t 21)(Succ(t 20))Tree[c;Physical.declaration a]);
 space:le G(it Price.levels(t 20))(t 0);
 height:le G(ceiling c)(t 8)
}.
Arguments world {_ _ _ _ _} _.
Arguments guard {_ _ _ _ _} _.
Arguments declaration {_ _ _ _ _} _.
Arguments space {_ _ _ _ _} _.
Arguments height {_ _ _ _ _} _.
Definition source G t tags a c(s:frame G t tags a c):derives G(raw(t 20)(t 21)):=
 and_left _ _ _(and_left _ _ _(Agreement.entry _ _ _ (world s))).
Lemma child G t tags a c (s:frame G t tags a c):le G c(t 8).
Proof. exact(transitive _ _ _ _(ArithmeticDigitBounds.extend_left G(Succ c)c)(height s)). Qed.
Lemma move G J f t tags a c(m:mv G J f)(s:frame G t tags a c):frame J(act f t)(rn f tags)(act f a)(rn f c).
Proof.
 constructor.
 - exact(Grade.trace_move _ _ _ _ _ m(world s)).
 - pose proof(m _ (guard s))as h;rewrite Envelope.guard_ren in h;exact h.
 - pose proof(m _ (declaration s))as h;rewrite fact_rename in h;cbn [map]in h;rewrite Extension.decl_ren in h;exact h.
 - pose proof(m _ (space s))as h;cbn [rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
 - exact(m _ (height s)).
Qed.
Definition staged G t tags a c q R H (s:frame G t tags a c)(src:derives G(raw q R))
 (dim:derives G(Depth.model(Schedule.depth q)H))(inc:le G(t 20)q)(fee:le G(it Price.levels q)(t 0)):
 ManuscriptFaithfulFlexible.Stage.at_frame G t tags q R H a c(t 0)(ceiling c).
Proof.
 constructor;[exact(world s)|exact src|exact dim| |exact fee|apply reflexive|exact(height s)].
 exact(Physical.at_receiver _ _ _ _ _ _ _ _ _ (source _ _ _ _ _ s)src dim inc
  (ArithmeticTermTowerBounds.monotone 256 _ _ _ inc)(guard s)(declaration s)).
Defined.
Print Assumptions staged.
