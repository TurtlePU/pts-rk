(** Pay the declaration lookup at its own binary length on the original
    segment. The full weakening fee still fits above this preceding digit. *)
From SourceInduction Require Import Assembler.
From ManuscriptLookupCaller Require Funding.
From ManuscriptLookupInduction Require Walk.
From ManuscriptLookupExtension Require Step Extension.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptWeakPrice Require Price.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFaithfulPrefix Require Stage.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticTreeCodes.ArithmeticTreeCodes.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation old e op xs:=(fact(e 21)(Succ(e 20))op xs).
Local Abbreviation sched:=Funding.schedule.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac carry row move name:=pose proof(move _ row)as name;rewrite fact_rename in name;cbn [map rename_term]in name.
Lemma cheapest G e a c j X b l i v
 (raw:certificate G(sched e))(seg:derives G(frame(sched e)))
 (tree:derives G(old e Tree[c;Physical.declaration a]))(lookup:derives G(old e Lookup[a 1;j;X]))
 (req:derives G(PacketSchedule.request 814(sched e)c b l i v))(fee:le G(it Price.scope_levels v)(e 0)):
 derives G(Stage.packet e(a 0)(a 1)X c).
Proof.
 pose(rem:=and_right _ _ _ req);pose(lo:=and_left _ _ _ rem).
 pose(hi:=and_left _ _ _(and_right _ _ _ rem));pose(stop:=and_right _ _ _(and_right _ _ _ rem)).
 set(pos:=index 814(e 15)l). pose(inside:=transitive _ _ _ _ lo hi).
 eapply(ArithmeticSourceModelWitnesses.with_digit G(e 11)(e 12)(e 13)(e 14)pos _ (and_left _ _ _ seg)inside).
 intros J f q m cap digit;rewrite Stage.moved;unfold pos in digit;rewrite index_ren in digit.
 pose proof(m _ seg)as ss;rewrite frame_ren in ss.
 pose proof(m _ lo)as ll;cbn[rename_formula]in ll;rewrite index_ren in ll.
 pose proof(m _ inside)as fit;cbn[rename_formula]in fit;rewrite index_ren in fit.
 pose proof(m _ stop)as vv;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in vv.
 pose(ord:=ArithmeticWorkerBodyEnvironment.digit_order J _ _ _ _ _ _ _ _ (and_left _ _ _ ss)ll(m _ hi)digit vv).
 pose(first:=and_right _ _ _ ss).
 pose(wq:=transitive _ _ _ _ (and_right _ _ _ first)(ArithmeticWorkerBodyEnvironment.digit_order J _ _ _ _ _ _ _ _
 (and_left _ _ _ ss)(ArithmeticAdditionCancellation.extend_right _ _ _)fit(and_left _ _ _ first)digit)).
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 pose proof(m _ (and_left _ _ _ req))as bin;unfold SourceLengths.binary_row in bin;rewrite fact_rename in bin;carry tree m tr;rewrite Extension.decl_ren in tr;carry lookup m lk.
 pose proof(m _ raw)as src;unfold certificate in src;rewrite model_rename in src.
 apply(Stage.put _ _ _ _ _ _ (rn f l)q (Workspace.field _ _ _ _ _ 2 bin)cap).
 apply(and_intro _ _ _ digit);apply(and_intro _ _ _ wq).
 apply(and_intro _ _ _ (transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone Price.scope_levels _ _ _ ord)paid)).
 exact(Walk.at_typing_request J(sched(act f e))(rn f c)(rn f(a 0))(rn f(a 1))(rn f(a 4))(unary TSort(rn f(a 5)))
 (rn f b)(rn f l)(index 814(rn f(e 15))(rn f l))q(rn f j)(rn f X)src ss tr
 (and_intro _ _ _ bin(and_intro _ _ _(reflexive _ _)(and_intro _ _ _ fit digit)))cap lk).
Qed.

Theorem from_extension G e a c i X (entry:derives G(TraceEntry.entry e))
 (parent:derives G(old e Tree[Step.parent a c;RuleGraph.label RuleGraph.extend a]))
 (occ:derives G(PhysicalOccurrence.occurs(e 20)(e 8)(Step.parent a c)))
 (decl:derives G(old e Tree[c;Physical.declaration a]))(tail:derives G(old e Lookup[a 1;i;X])):
 derives G(Stage.packet e(a 0)(a 1)X c).
Proof.
 eapply(Funding.from_occurrence _ _ _ _ _ entry parent occ);intros J f m bits L F;rewrite Stage.moved.
 pose proof(Funding.request F)as req;rewrite Step.parent_ren in req.
 set(a':=act f a);set(e':=act f e);set(c':=rn f c).
 eapply(ManuscriptLookupInduction.Funding.first J(sched e')(Step.parent a' c')
 (RuleGraph.label RuleGraph.extend a')(nc 1)(codes [a' 0;a' 1;a' 4;a' 5])c'(codes [])bits L _ _ _
 (Funding.original F)(Funding.segment F)(eq_reflexivity _ _)req).
 intros I g more b len idx z request _ _ price;rewrite Stage.moved.
 carry decl m t1;rewrite Extension.decl_ren in t1;carry t1 more t2;rewrite Extension.decl_ren in t2.
 carry tail m l1;carry l1 more l2.
 pose proof(more _ (Funding.original F))as md;rewrite model_rename in md.
 pose proof(more _ (Funding.segment F))as sf;rewrite frame_ren in sf.
 exact(cheapest I(act g e')(act g a')(rn g c')(rn g(rn f i))(rn g(rn f X)) b len idx z md sf t2 l2 request price).
Qed.
Print Assumptions from_extension.
