(** Every selected variable in the initial indexed copy receives the
    complete shifted subtree of the actual preceding argument, at the
    very mark fixed before the history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftCoherenceSetup ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyBetaEdge
 ArithmeticFusedSelectedContext ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkSource ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkRegister
 ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftSelected ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFactTransport.
Module ArithmeticFusedSelectedIndexedOperand.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation src:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation Q:=(ArithmeticFusedOccurrenceCopyShiftQuery.motive src).
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation book:=ArithmeticFusedSelectedTypedMarkQuery.book.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation zmodel:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.position.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded.
Local Abbreviation cond:=ArithmeticOffsetSubstitutionSetup.conditions. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyShiftSelected.fields.
Local Abbreviation state:=ArithmeticFusedSelectedContext.state. Local Abbreviation base:=ArithmeticOffsetSubstitutionSetup.source_bound.
Definition before G X Z (w p:fs) D T h (M:derives G(ready X))(S:derives G(zmodel X Z))(A:derives G(models p))
 (booked:derives G(book X Z w(p 31)))(limit:p 30=cap X w)(room:derives G(Le(ArithmeticRankStampWitness.carrier(obs X))(p 1)))
 (typed:derives G(ty(obs X)(w 3)D(w 5)T))(marked:derives G(payload X(w 3)D(w 5)(w 7)(w 6)h))(H:derives G(row X Z(w 3)D(w 5)T(w 6))):
 derives G(And(ent(pars p)Zero(w 3)(w 5)(w 6)(w 7)h)(good Q p(w 3)(w 5)(w 6))).
Proof.
 pose(rank:=ArithmeticFusedSelectedTypedMarkRegister.register G X p(w 3)D(w 5)T(w 6)(w 7)h M A room typed marked).
 apply and_intro;[exact rank|eapply ArithmeticFusedSelectedTypedMarkSource.tree;[exact M|exact S|eapply and_left;eapply and_right;exact A|exact booked|exact limit|exact H|exact rank]].
Qed.
Definition offset G X P w p N E b n x old T d i h d0 i0 h0 (F:derives G(funded X P w))(M:derives G(models p))(ctx:derives G(state X P w N E b n x))
 (typed:derives G(ty(obs X)N E old T))(oldrank:derives G(ent(pars p)d0(w 3)(w 5)(w 6)i0 h0))(tree:derives G(good Q p(w 3)(w 5)(w 6)))(r:derives G(ent(pars p)d n x(w 6)i h)):
 derives G(good Q p n x(w 6)).
Proof.
 pose(C:=and_left _ _ _ F);pose(en:=and_left _ _ _ (and_right _ _ _ ctx));pose(H:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ctx))).
 assert(bound:derives G(Le b(base P))).
 { eapply transitive;[|eapply and_left;eapply and_right;exact F];eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typed)];
   eapply right_equality;[apply symmetry;eapply and_left;exact ctx|apply ArithmeticDigitBounds.extend_left]. }
 pose(sc:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P(w 3)Zero b(w 5)x C bound(zero _ _)(and_right _ _ _ (and_right _ _ _ F))H).
 eapply(ArithmeticFusedOccurrenceCopyShiftReconstruction.run G Q p(fields P b)d n x(w 6)i h).
 - apply and_intro;[eapply and_left;eapply and_right;exact M|apply and_intro;[exact(ArithmeticOffsetSubstitutionSetup.raw_source_model G P C)|exact(ArithmeticOffsetShiftCoherenceSetup.offset_model _ _ (ArithmeticOffsetSubstitutionSetup.coherence_conditions G P C))]].
 - exact(ArithmeticFusedOccurrenceCopyShiftClosure.at_offset G src p P b M C).
 - exact r.
 - eapply(ArithmeticFusedOccurrenceCopyShiftChildren.insert G Q p(fields P b)n x(w 6)(w 3)(w 5)d0 i0 h0 Zero);[exact oldrank|exact tree|exact en|apply zero|exact H|].
   eapply ArithmeticFactTransport.transport;[|exact sc];repeat first[split|apply eq_reflexivity|apply symmetry;exact en|exact tt].
Qed.
Theorem selected G X P w p N E b c n x old lab u m T d i h d0 i0 h0 (F:derives G(funded X P w))(M:derives G(models p))
 (C:derives G(cm(box w)))(H:derives G(pos X P w N E b c n x old lab u m))(pick:derives G(picked(box w)c old))
 (typed:derives G(ty(obs X)N E old T))(oldrank:derives G(ent(pars p)d0(w 3)(w 5)(w 6)i0 h0))(tree:derives G(good Q p(w 3)(w 5)(w 6)))(rank:derives G(ent(pars p)d n u m i h)):
 derives G(good Q p n u m).
Proof.
 pose(same:=ArithmeticFusedOccurrenceCopyBetaEdge.selected G(box w)c x(w 6)old lab u m C(and_right _ _ _ (and_right _ _ _ H))pick).
 pose(raw:=and_left _ _ _ same);pose(mark:=and_right _ _ _ same).
 eapply ArithmeticFusedOccurrenceCopyTreeLive.change;[apply eq_reflexivity|apply symmetry;exact raw|apply symmetry;exact mark|].
 eapply(offset G X P w p N E b n x old T d i h d0 i0 h0);[exact F|exact M|eapply and_right;eapply and_left;exact H|exact typed|exact oldrank|exact tree|].
 eapply ArithmeticFactTransport.transport;[|exact rank];repeat first[split|apply eq_reflexivity|exact raw|exact mark|exact tt].
Qed.
End ArithmeticFusedSelectedIndexedOperand.
Print Assumptions ArithmeticFusedSelectedIndexedOperand.selected.
