(** Pay the operator regularity computation at the actual premise-list
    digit. A packet at the final formation digit would be too late here. *)
From Stdlib Require Import List.
From SourceInduction Require SourceLengths PacketSchedule.
From ManuscriptWholeStart Require Formation.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Reserve.
From ManuscriptFullCutFunding Require Child.
From ManuscriptTraceRegularity Require Trace.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticTypedSourceTreeViews ArithmeticBoundedDigits ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticBoundedDigitSubstitution.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation at_digit t i z := (ArithmeticBoundedDigits.digitF(t 14)(t 13)(SourceLengths.index 814(t 15)i)z).
Lemma at_binary G t W p d D s T bits len lo
 (entry:derives G(TraceEntry.entry t))(cap:derives G(Le(t 20)W))
 (old:derives G(row(t 20)(t 21)Tree[p;tj d D s T]))
 (binary:derives G(row(t 20)(t 21)Binary[p;bits;len]))
 (small:derives G(Le len lo))(limit:derives G(Le lo(t 10)))
 (digit:derives G(at_digit t lo W)):derives G(Reserve.typed W d D T p).
Proof.
 pose(frame:=and_left _ _ _ entry).
 pose(parts:=and_right _ _ _(and_right _ _ _ frame)).
 pose(start:=and_right _ _ _ parts).
 assert(stop:derives G(Le(ManuscriptHeightEquality.Formation.stop t)(t 11))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial t) Zero frame(zero _ _)). }
 pose(produced:=Formation.source G(fun i=>nth i[t 20;t 21;t 11;t 12;t 13;t 14;t 15;t 16] Zero)
   p(tj d D s T)bits len (SourceLengths.index 814(t 15)lo) W (and_left _ _ _ frame)
   (and_intro _ _ _ (and_left _ _ _ parts)(and_intro _ _ _ (and_left _ _ _ start)(and_left _ _ _(and_right _ _ _ start))))
   old binary (SourceLengths.index_mono 814 G(t 15)len lo small)
   (transitive _ _ _ _ (SourceLengths.index_mono 814 G(t 15)lo(t 10)limit)stop) digit).
 rewrite Classifier.components in produced.
 exact(Trace.specialize G Joint.extra W p d D s T (t 20)(t 21)cap old(and_left _ _ _ produced)).
Qed.
Theorem from_list G t W p q d D s T bits lo
 (entry:derives G(TraceEntry.entry t))(cap:derives G(Le(t 20)W))
 (old:derives G(row(t 20)(t 21)Tree[p;tj d D s T]))
 (binary:derives G(row(t 20)(t 21)Binary[codes[p;q];bits;lo]))
 (limit:derives G(Le lo(t 10)))(digit:derives G(at_digit t lo W)):
 derives G(Reserve.typed W d D T p).
Proof.
 pose(raw:=and_left _ _ _(and_left _ _ _ entry)).
 pose(occ:=and_left _ _ _(PhysicalOccurrence.children G(t 20)(codes[p;q])p(codes[q])
   (PhysicalOccurrence.root _ _ _)(Payment.within _ _ _ _ _ 0 binary))).
 pose(data:=Binary.from_occurrence _ _ _ _ _ _ p raw binary(Payment.within _ _ _ _ _ 0 old)occ).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact data].
 match goal with |-derives (?F::?C) _ =>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(t 20)F);
 pose(pair:=here C F)end.
 pose proof(m _ entry)as et;rewrite TraceEntry.entry_ren in et.
 pose proof(m _ old)as child;rewrite fact_rename in child;cbn [map] in child;rewrite ArithmeticTypedSourceTreeViews.tj_rename in child.
 pose proof(m _ digit)as hit;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,SourceLengths.index_ren in hit.
 unfold ArithmeticQuantifierBlocks.raise;rewrite Reserve.moved.
 eapply(at_binary _ _ _ _ _ _ _ _ (Var 1)(Var 0) _ et(m _ cap)child
   (and_left _ _ _ pair)(and_right _ _ _ pair)(m _ limit)hit).
Qed.
Print Assumptions from_list.
