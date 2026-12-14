(** Evaluate a measured source induction at an occurrence of the actual
    checker trace. The typing component is shared with equality and context
    invariants chosen by the local builders. *)
From Stdlib Require Import List Lia.
From SourceInduction Require Assembler PacketRows SourceLengths PacketSchedule.
From ManuscriptFormationGraph Require ProductRows.
From ManuscriptFormationOperator Require Driver Reserve.
From ManuscriptFormationOffer Require Publish Measured.
From ManuscriptHeightEquality Require TraceEntry Formation Resources.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage SubjectTags.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticTowerRowSyntax ArithmeticAdditionCancellation ArithmeticUniversalBlocks
 ArithmeticTypedSourceTreeViews ArithmeticSourcePremiseInduction ArithmeticCallSyntax ArithmeticTermTowerBounds
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticDomainSyntax ArithmeticBoundedClauseSyntax.
Import ListNotations StructuralCodes ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation rr V R:=(fact R(Succ V)).
From ManuscriptWholeSourceWalk Require Walk.
From ManuscriptMeasuredRules Require Classifier Generic.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationEquality Require Joint.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptBinderBudget Require Funding Wide.
Local Abbreviation rich:=Classifier.joint.
Section Source.
Variable prod:Wide.at_rule rich RuleGraph.product_eq.
Variable lam:Wide.at_rule rich RuleGraph.lambda_eq.
Theorem at_subtree
 G a p j bin len (entry:derives G(TraceEntry.entry a))
 (subtree:derives G(rr(a 20)(a 21)Tree[p;j]))(bits:derives G(rr(a 20)(a 21)Binary[p;bin;len]))
 (length:derives G(Le len(a 10))):derives G(PacketSchedule.packet rich(a 0)p j).
Proof.
 pose(frame:=and_left _ _ _ entry). pose(fields:=and_right _ _ _(and_right _ _ _ frame)).
 pose(start:=and_right _ _ _ fields). pose(segment:=and_left _ _ _ fields).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 assert(room:derives G(Le(Formation.stop a)(a 11))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial a)Zero frame(zero _ _)). }
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ segment room).
 eapply(Walk.run prod lam G(fun i=>nth i[a 20;a 21;a 11;a 12;a 13;a 14;a 15;a 16] Zero)p j bin len(Formation.stop a)(a 0)).
 - exact(and_left _ _ _ frame).
 - exact(and_intro _ _ _ segment(and_intro _ _ _(and_left _ _ _ start)(and_left _ _ _(and_right _ _ _ start)))).
 - exact subtree.
 - exact bits.
 - exact(SourceLengths.index_mono 814 G(a 15)len(a 10)length).
 - exact room.
 - exact mark.
Qed.
Theorem at_occurrence
 G a c j (entry:derives G(TraceEntry.entry a))(subtree:derives G(rr(a 20)(a 21)Tree[c;j]))
 (physical:derives G(PhysicalOccurrence.occurs(a 20)(a 8)c)):derives G(PacketSchedule.packet rich(a 0)c j).
Proof.
 pose(frame:=and_left _ _ _ entry). pose(point:=and_left _ _ _(and_right _ _ _ frame)).
 pose(bytes:=Binary.from_occurrence G(a 20)(a 21)(a 8)(a 7)(a 10)c(and_left _ _ _ frame)(and_left _ _ _ point)
     (Payment.within _ _ _ _ _ 0 subtree)physical).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bytes].
 match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(a 20)F);
 pose(row:=and_left _ _ _(here C F));pose(length:=and_right _ _ _(here C F))end.
 pose proof(m _ entry)as moved;rewrite TraceEntry.entry_ren in moved.
 pose proof(m _ subtree)as child;rewrite fact_rename in child.
 unfold ArithmeticQuantifierBlocks.raise;rewrite PacketSchedule.packet_ren.
 exact(at_subtree _ _ _ _ (Var 1)(Var 0)moved child row length).
Qed.
Theorem tagged
 G a tags c d D s T (entry:derives G(TraceEntry.entry a))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(a 0))tags))
 (old:derives G(rr(a 20)(a 21)Tree[c;tj d D s T]))
 (site:derives G(PhysicalOccurrence.occurs(a 20)(a 8)c)):derives G(Measured.result(Trace.target a tags d D T c)).
Proof.
 pose(src:=and_left _ _ _(and_right _ _ _ entry)).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 pose(width:=Formation.original_width _ _ _ (and_left _ _ _ entry)mark).
 pose(proof:=at_occurrence _ _ _ _ entry old site).
 apply(Publish.from_stage G(Trace.target a tags d D T c)(a 0)).
 - exact(and_intro _ _ _(Resources.original _ _ src)(and_intro _ _ _ tagger(Resources.depth _ _ src))).
 - apply reflexive.
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   do 7 eapply and_right;exact entry.
 - rewrite Classifier.components in proof.
   exact(Trace.specialize _ Joint.extra _ _ _ _ _ _ _ _ width old(and_left _ _ _ proof)).
Qed.
End Source.
Print Assumptions tagged.
