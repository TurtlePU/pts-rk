(** Install the bounded cut observation on the tree that the replay has
    actually written, retaining its two issue-port ranks at binders. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier.
From ManuscriptFullCutWalk Require Site Endpoint.
From ManuscriptFundedStructural Require Envelope.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause CutBranches.
From ManuscriptShiftInduction Require Emit Selected.
From ManuscriptShiftHandler Require Slots.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Rows Case Point Tables Observe Evidence Schema.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation op_of:=TaggedReplay.instruction.
Definition observer:=ManuscriptFullCutWalk.Endpoint.observed ManuscriptFullCutObserver.Schema.K.
Lemma link G e op a b ps qs n k (base:Case.facts G e op a b ps qs)
 (price:derives G(Le(Workspace.price(e 1))(e 5)))(node:derives G(Evidence.literal e op a b n k)):
 Emit.node G ManuscriptFullCutObserver.Schema.K e(op_of op)a b ps qs.
Proof.
 unfold Emit.node,Selected.link;apply imp_intro;apply under.
 apply ManuscriptFullCutObserver.Schema.put;intros J f m w fit q;rewrite !Emit.digit_ren,!CutClause.label_ren in q.
 pose(D:=Case.move _ _ _ _ _ _ _ _ _ m base).
 pose proof(m _ node)as r;rewrite Evidence.moved in r.
 pose(p:=Point.decode _ _ _ _ _ _ _ _ fit q).
 pose proof(m _ price)as room;cbn [rename_formula]in room;unfold Workspace.price in room;rewrite ArithmeticTermTowerBounds.iterate_rename in room.
 exact(Observe.run _ _ _ _ _ _ _ _ D room(Evidence.view _ _ _ _ _ _ _ _ _ _ _ _ (Case.src D)p r)fit q).
Qed.
Theorem issued G e v s op a ps b n k (D:ManuscriptFullCutWalk.Site.site G Tables.X true e v s(op_of op)a ps)
 (fresh:derives G(RuleGraph.guard(e 5)(e 6)(op_of op)b))
 (evidence:derives G(Evidence.literal e op a b n k)):
 Emit.seal G ManuscriptFullCutObserver.Schema.K e(op_of op)a b ps.
Proof.
 intros J f qs m len links written tree.
 pose(site:=ManuscriptFullCutWalk.Site.move _ _ _ _ _ _ _ _ _ _ _ m D).
 pose(tab:=ManuscriptFullCutWalk.Site.setup site);pose(src:=and_left _ _ _(and_right _ _ _ tab));pose(dst:=and_left _ _ _(and_left _ _ _ tab)).
 pose(geom:=and_left _ _ _(ManuscriptFullCutWalk.Site.ambient site)).
 pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom))))).
 pose(bq:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ tab)))).
 pose(room:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 256 _ _ _ wb)bq).
 pose(inc:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 _ _)room).
 pose(head:=and_left _ _ _(and_right _ _ _(and_right _ _ _ geom))).
 pose(optr:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity _ _)head(and_left _ _ _(and_right _ _ _(and_right _ _ _ tab)))).
 pose proof(ManuscriptFullCutWalk.Site.extra site)as tables;rewrite Tables.applied in tables.
 pose proof(ManuscriptFullCutWalk.Site.arity site)as old;rewrite Slots.length_kids in old,len.
 pose proof(m _ evidence)as eqs;rewrite Evidence.moved in eqs.
 pose proof(m _ fresh)as guard;rewrite ManuscriptFundedStructural.Envelope.guard_ren in guard.
 eapply link;[|exact room|exact eqs].
 exact(Case.Facts _ _ _ _ _ _ _ tables src dst inc optr(ManuscriptFullCutWalk.Site.guard site)guard old len
 (Rows.collect _ _ _ _ _ _ _ _ old(ManuscriptFullCutWalk.Site.children site)written links)).
Qed.
Print Assumptions issued.
