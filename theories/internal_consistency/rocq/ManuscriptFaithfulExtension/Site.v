(** Source evidence for a physical context extension, and the receiving
    models in which the transformed lookup must be written. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticArgumentPruning
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticScopeCarrier.
From ManuscriptPassSize Require RankWindow.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptFaithfulWrites Require Payment.
From ManuscriptFaithfulNewest Require Stage.
From ManuscriptShiftFunding Require Price.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step Extension.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagPackets Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Record original G (t:env) tags a c:Type:=Original {
 world:Agreement.trace G t tags;
 parent:derives G(row(t 20)(t 21)Tree[Step.parent a c;RuleGraph.label RuleGraph.extend a]);
 occurrence:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(Step.parent a c));
 guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.extend a);
 declaration:derives G(row(t 20)(t 21)Tree[c;Physical.declaration a])
}.
Record receiver G (t:env) W P V K D E A g b:Type:=Receiver {
 destination:derives G(raw W P); grades:derives G(TypingProgram.model V P(Succ W)K);
 included:le G(t 0)W; tag_room:le G(Storage.ceiling(t 0))b;
 raw_room:le G(t 0)b; payment:derives G(Payment.room b W V D E A g);
 prefix_code:derives G(row W P Code[D]); domain:derives G(row W P Code[A])
}.
Set Implicit Arguments.
Arguments world {_ _ _ _ _} _.
Arguments parent {_ _ _ _ _} _.
Arguments occurrence {_ _ _ _ _} _.
Arguments guard {_ _ _ _ _} _.
Arguments declaration {_ _ _ _ _} _.
Arguments destination {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments grades {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments included {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments tag_room {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments raw_room {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments payment {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments prefix_code {_ _ _ _ _ _ _ _ _ _ _} _.
Arguments domain {_ _ _ _ _ _ _ _ _ _ _} _.
Unset Implicit Arguments.
Definition entry G t tags a c (s:original G t tags a c):=Agreement.entry _ _ _ (world s).
Definition source G t tags a c (s:original G t tags a c): derives G(raw(t 20)(t 21)):=
 and_left _ _ _(and_left _ _ _(entry _ _ _ _ _ s)).
Definition trace_raw G t tags a c (s:original G t tags a c): derives G(raw(t 0)(t 1)):=
 Resources.original _ _(and_left _ _ _(and_right _ _ _(entry _ _ _ _ _ s))).
Lemma under_source G J f t tags a c (m:mv G J f)(s:original G t tags a c):
 original J(act f t)(rn f tags)(act f a)(rn f c).
Proof.
 constructor.
 - exact(Grade.trace_move _ _ _ _ _ m(world s)).
 - pose proof(m _ (parent s))as r;rewrite fact_rename in r;cbn [map]in r;rewrite Step.parent_ren,CutClause.label_ren in r;exact r.
 - pose proof(m _ (occurrence s))as r;rewrite PhysicalOccurrence.occurs_ren,Step.parent_ren in r;exact r.
 - pose proof(m _ (guard s))as r;rewrite Envelope.guard_ren in r;exact r.
 - pose proof(m _ (declaration s))as r;rewrite fact_rename in r;cbn [map]in r;rewrite Extension.decl_ren in r;exact r.
Qed.
Lemma under_receiver G J f t W P V K D E A g b (m:mv G J f)(s:receiver G t W P V K D E A g b):
 receiver J(act f t)(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(rn f A)(rn f g)(rn f b).
Proof.
 destruct s as [dst six inc room size pay pc code];constructor.
 - pose proof(m _ dst)as r;rewrite model_rename in r;exact r.
 - pose proof(m _ six)as r;rewrite TypingViews.model_ren in r;exact r.
 - exact(m _ inc).
 - pose proof(m _ room)as r;cbn [rename_formula]in r;rewrite TagPackets.ceiling_ren in r;exact r.
 - exact(m _ size).
 - pose proof(m _ pay)as r;unfold Payment.room in *;cbn [rename_formula]in r;
   rewrite !ArithmeticBinaryConstructors.binary_rename in r;unfold ManuscriptArithmeticPass.Workspace.price in *;
   rewrite !ArithmeticTermTowerBounds.iterate_rename in r;exact r.
 - pose proof(m _ pc)as r;rewrite fact_rename in r;exact r.
 - pose proof(m _ code)as r;rewrite fact_rename in r;exact r.
Qed.
Lemma budget G t tags a c (site:original G t tags a c):le G(Step.parent a c)(t 8).
Proof.
 pose(root:=and_right _ _ _(and_left _ _ _(entry _ _ _ _ _ site))).
 unfold ManuscriptPassSize.RankWindow.input in root.
 eapply PhysicalOccurrence.below_root;[|exact(ManuscriptObservationCost.Payment.within _ _ _ _ _ 0(parent site))|exact(occurrence site)].
 unfold ArithmeticTypedSourceTreeViews.root_point in *.
 exact(ManuscriptObservationCost.Payment.within _ _ _ _ _ 0(and_left _ _ _(and_left _ _ _ root))).
Qed.
Definition staged G t tags a c q R H (s:original G t tags a c)(raw:derives G(model q R(Succ q)))
 (dim:derives G(Depth.model(Schedule.depth q)H))(inc:le G(t 20)q)(paid:le G(it Price.levels q)(t 0)):
 Stage.at_frame G t tags q R H a c(t 0).
Proof.
 constructor;[exact(world s)|exact raw|exact dim| |exact paid|apply reflexive|exact(budget _ _ _ _ _ s)].
 exact(Physical.at_receiver _ _ _ _ _ _ _ _ _ (source _ _ _ _ _ s)raw dim inc
   (ArithmeticTermTowerBounds.monotone 256 _ _ _ inc)(guard s)(declaration s)).
Defined.
Print Assumptions budget.
Print Assumptions staged.
