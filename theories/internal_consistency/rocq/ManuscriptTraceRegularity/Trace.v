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
Definition branch z c j (a:nat->term):=
 Imp(Eq j(tj(a 0)(a 1)(a 2)(a 3)))(Reserve.typed z(a 0)(a 1)(a 3)c).
Definition property z c j:=ArithmeticBoundedQuantifierBlocks.alls 4 z (branch(up 4 z)(up 4 c)(up 4 j)Var).
Lemma small z c j:bounded(property z c j).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|apply Reserve.bounded_typed]. Qed.
Lemma branch_sub z c j a f:subst_formula f(branch z c j a)=branch(st f z)(st f c)(st f j)(fun i=>st f(a i)).
Proof. unfold branch;cbn [subst_formula];rewrite ProductRows.tj_sub,Reserve.applied;reflexivity. Qed.
Lemma applied z c j f:subst_formula f(property z c j)=property(st f z)(st f c)(st f j).
Proof. unfold property;rewrite ArithmeticUniversalBlocks.block_subst,branch_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition template extra:=And(property(Var 2)(Var 1)(Var 0))extra.
Lemma specialize G extra z c d D s T W R (width:derives G(Le W z))
 (old:derives G(rr W R Tree[c;tj d D s T]))
 (has:derives G(PacketSchedule.packet(template extra)z c(tj d D s T))):
 derives G(Reserve.typed z d D T c).
Proof.
 pose(a:=fun i=>nth i[d;D;s;T]Zero).
 pose proof(Workspace.field _ _ _ _ _ 1 old)as label;cbn[nth]in label.
 assert(fit:forall i,i<4->derives G(Le(a i)z)).
 { intros [|[|[|[|i]]]] idx;try lia;unfold a;cbn[nth]. all:eapply transitive;[|exact width];unfold tj,unary in label;PacketRows.component label. }
 unfold PacketSchedule.packet,template in has;cbn [subst_formula]in has;rewrite applied in has.
 pose(all:=ArithmeticUniversalBlocks.assigned 4 G z _ a fit(and_left _ _ _ has)).
 rewrite branch_sub,!ArithmeticLocalAssignments.assign_up in all.
 exact(imp_elim _ _ _ all(eq_reflexivity _ _)).
Qed.

Theorem at_subtree P (bp:bounded P)(ops:Assembler.original_builders 2442 P)
 G a p j bin len (entry:derives G(TraceEntry.entry a))
 (subtree:derives G(rr(a 20)(a 21)Tree[p;j]))(bits:derives G(rr(a 20)(a 21)Binary[p;bin;len]))
 (length:derives G(Le len(a 10))):derives G(PacketSchedule.packet P(a 0)p j).
Proof.
 pose(frame:=and_left _ _ _ entry). pose(fields:=and_right _ _ _(and_right _ _ _ frame)).
 pose(start:=and_right _ _ _ fields). pose(segment:=and_left _ _ _ fields).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 assert(room:derives G(Le(Formation.stop a)(a 11))).
 { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact(PriorOccurrence.inside _ (TraceEntry.initial a)Zero frame(zero _ _)). }
 pose(node:=ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ segment room).
 eapply(Driver.assemble P bp ops G(fun i=>nth i[a 20;a 21;a 11;a 12;a 13;a 14;a 15;a 16] Zero)p j bin len(Formation.stop a)(a 0)).
 - exact(and_left _ _ _ frame).
 - exact(and_intro _ _ _ segment(and_intro _ _ _(and_left _ _ _ start)(and_left _ _ _(and_right _ _ _ start)))).
 - exact subtree.
 - exact bits.
 - exact(SourceLengths.index_mono 814 G(a 15)len(a 10)length).
 - exact room.
 - exact(and_left _ _ _(ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _ node mark)).
 - exact mark.
Qed.
Theorem at_occurrence P (bp:bounded P)(ops:Assembler.original_builders 2442 P)
 G a c j (entry:derives G(TraceEntry.entry a))(subtree:derives G(rr(a 20)(a 21)Tree[c;j]))
 (physical:derives G(PhysicalOccurrence.occurs(a 20)(a 8)c)):derives G(PacketSchedule.packet P(a 0)c j).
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
 exact(at_subtree P bp ops _ _ _ _ (Var 1)(Var 0)moved child row length).
Qed.
Definition target (a:nat->term) tags d D T c i:=nth i[a 0;a 1;tags;a 18;a 19;d;D;T;c]Zero.
Theorem tagged extra (small_extra:bounded extra)(ops:Assembler.original_builders 2442(template extra))
 G a tags c d D s T (entry:derives G(TraceEntry.entry a))
 (tagger:derives G(SubjectTags.model(Storage.ceiling(a 0))tags))
 (old:derives G(rr(a 20)(a 21)Tree[c;tj d D s T]))
 (site:derives G(PhysicalOccurrence.occurs(a 20)(a 8)c)):derives G(Measured.result(target a tags d D T c)).
Proof.
 pose(src:=and_left _ _ _(and_right _ _ _ entry)).
 pose(mark:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 pose(width:=Formation.original_width _ _ _ (and_left _ _ _ entry)mark).
 pose(proof:=at_occurrence (template extra)(bounded_and _ _ (small _ _ _)small_extra)ops _ _ _ _ entry old site).
 apply(Publish.from_stage G(target a tags d D T c)(a 0)).
 - exact(and_intro _ _ _(Resources.original _ _ src)(and_intro _ _ _ tagger(Resources.depth _ _ src))).
 - apply reflexive.
 - eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|].
   do 7 eapply and_right;exact entry.
 - exact(specialize _ extra _ _ _ _ _ _ _ _ width old proof).
Qed.
Print Assumptions at_occurrence.
Print Assumptions tagged.
