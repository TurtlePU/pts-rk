(** Schedule both measured equality endpoints at the genuine binary length
    of the premise list. Seven stored source registers fund the ten-bit
    separation used by the regularity computation. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths PacketSchedule.
From ManuscriptSignedBinders Require Transport.
From ManuscriptWholeStart Require Formation.
From ManuscriptWholePair Require Children.
From ManuscriptBinderBudget Require Length Funding.
From ManuscriptBinderSources Require Fields Intake.
From ManuscriptMeasuredRules Require Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptAnnotatedEquality Require Query Fold.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptSourceDescendants Require Binary.
From ManuscriptHeightEquality Require TraceEntry Formation.
From ManuscriptUntaggedEquality Require PriorOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses
 ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticDomainSyntax
 ArithmeticSourceWindowBudget ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticTowerFixedIteration.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation t:=Query.trace.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw t op xs:=(fact(t 21)(Succ(t 20))op xs).
Local Abbreviation pos t0 l:=(SourceLengths.index 814(t0 15)l).
Local Abbreviation mark t0 l W:=(ArithmeticBoundedDigits.digitF(t0 14)(t0 13)(pos t0 l)W).
Definition stop G t0 (entry:derives G(TraceEntry.entry t0)):le G(Formation.stop t0)(t0 11).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact(PriorOccurrence.inside _ (TraceEntry.initial t0)Zero(and_left _ _ _ entry)(zero _ _)). Qed.
Theorem member G t0 W c j cs bits lo
 (entry:derives G(TraceEntry.entry t0))(lim:le G lo(t0 10))(hit:derives G(mark t0 lo W))
 (old:derives G(raw t0 Tree[c;j]))(listrow:derives G(raw t0 Binary[cs;bits;lo]))
 (loc:derives G(PhysicalOccurrence.occurs(t0 20)cs c)):
 derives G(PacketSchedule.packet Classifier.joint W c j).
Proof.
 pose(F:=and_left _ _ _ entry). pose(parts:=and_right _ _ _(and_right _ _ _ F)).
 pose(bin:=Binary.from_occurrence _ _ _ _ _ _ c(and_left _ _ _ F)listrow(Payment.within _ _ _ _ _ 0 old)loc).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact bin].
 match goal with |-derives (?A::?I)_=>pose(m:=ArithmeticSourceModelWitnesses.under_block 2 G(t0 20)A);
 pose(row:=and_left _ _ _(here I A));pose(h:=and_right _ _ _(here I A))end.
 pose proof(m _ entry)as fp;rewrite TraceEntry.entry_ren in fp.
 pose proof(m _ old)as child;rewrite fact_rename in child.
 pose proof(m _ hit)as stage;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,SourceLengths.index_ren in stage.
 unfold ArithmeticQuantifierBlocks.raise;rewrite PacketSchedule.packet_ren.
 pose(v:=act (fun i=>2+i)t0). pose(fr:=and_left _ _ _ fp). pose(seg:=and_right _ _ _(and_right _ _ _ fr)).
 pose(st:=and_right _ _ _ seg).
 pose(top:=transitive _ _ _ _ (SourceLengths.index_mono 814 _ (v 15)_ _(m _ lim))(stop _ v fp)).
 eapply(ManuscriptWholeStart.Formation.source _ (fun i=>nth i[v 20;v 21;v 11;v 12;v 13;v 14;v 15;v 16] Zero)
  _ _ (Var 1)(Var 0)(pos v (rn(fun i=>2+i)lo)) _).
 - exact(and_left _ _ _ fr).
 - exact(and_intro _ _ _ (and_left _ _ _ seg)(and_intro _ _ _ (and_left _ _ _ st)(and_left _ _ _(and_right _ _ _ st)))).
 - exact child.
 - exact row.
 - exact(SourceLengths.index_mono 814 _ (v 15)_ _ h).
 - exact top.
 - exact stage.
Qed.

Lemma obtain G t0 lo L Z (entry:derives G(TraceEntry.entry t0))
 (gap:le G(ArithmeticTowerFixedIteration.advance 10 lo)L)(lim:le G L(t0 10))
 (use:forall J f,mv G J f->forall W,derives J(mark(act f t0)(rn f lo)W)->
 le J(rn f(t0 20))W->le J(it 8140 W)(rn f(t0 0))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(F:=and_left _ _ _ entry). pose(points:=and_right _ _ _(and_right _ _ _ F)).
 pose(tower:=and_left _ _ _ points).
 pose(stoprow:=and_left _ _ _(and_right _ _ _(and_right _ _ _ entry))).
 pose(base:=and_left _ _ _(and_right _ _ _ points)).
 pose(inc:=and_left _ _ _(and_right _ _ _(and_right _ _ _ points))).
 pose(steps:=transitive _ _ _ _ (Funding.blocks 10 G(t0 15)lo)
 (SourceLengths.index_mono 814 G(t0 15)_ _ (transitive _ _ _ _ gap lim))).
 pose(top:=stop _ _ entry).
 assert(room:le G(pos t0 lo)(t0 11)).
 { eapply transitive;[|exact top]. eapply transitive;[|exact steps].
   eapply right_equality;[apply ArithmeticEquality.symmetry,ArithmeticTowerFixedIteration.advance_add|apply ArithmeticAdditionCancellation.extend_right]. }
 eapply(ArithmeticSourceModelWitnesses.with_digit _ _ _ _ _ (pos t0 lo)_ tower room).
 intros J f W m _ hit;rewrite SourceLengths.index_ren in hit.
 pose proof(m _ entry)as E;rewrite TraceEntry.entry_ren in E.
 pose(fr:=and_left _ _ _ E). pose(pay:=and_right _ _ _(and_right _ _ _ fr)). pose(tw:=and_left _ _ _ pay).
 pose proof(m _ top)as last;cbn [rename_formula]in last;rewrite Formation.stop_ren in last.
 pose proof(m _ room)as address;cbn [rename_formula]in address;rewrite SourceLengths.index_ren in address.
 apply(use J f m W hit).
 - eapply transitive;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ pay)))|].
   eapply(ArithmeticSourceWindowBudget.repeated 0);[exact tw|apply ArithmeticAdditionCancellation.extend_right|
   exact address|exact(and_left _ _ _(and_right _ _ _ pay))|exact hit].
 - eapply(ArithmeticSourceWindowBudget.repeated 8140);[exact tw| |exact last|exact hit|
    exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ E)))].
   pose proof(m _ steps)as s;cbn [rename_formula]in s;rewrite ArithmeticTowerFixedIteration.advance_rename,!SourceLengths.index_ren in s;exact s.
Qed.
Print Assumptions member.
Print Assumptions obtain.
