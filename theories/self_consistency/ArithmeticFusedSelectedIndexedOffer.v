(** The copied operator of an authentic original application issues its
    exact domain and codomain prices. When it is a lambda, it is the
    shifted preceding operand at the selected index in this very copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankStampNodes ArithmeticRankedLookupInterfaces ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup
 ArithmeticOffsetSubstitutionCarrier ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticFusedOccurrenceCopyRequests
 ArithmeticFusedOccurrenceCopyCanonicalQuery ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyShiftClosure ArithmeticOriginalApplicationOccurrences ArithmeticFusedSelectedQueryLambda
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedPathStart ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedQuery
 ArithmeticFusedSelectedIndexedTable ArithmeticBinaryConstructors ArithmeticFusedZeroHead ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedOperandLookup ArithmeticFactTransport.
Module ArithmeticFusedSelectedIndexedOffer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation pi:=(binary TPi). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation Q:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation request:=(ArithmeticFusedOccurrenceCopyRequests.key (ArithmeticFusedOccurrenceCopyShiftQuery.motive Q) true).
Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence. Local Abbreviation book:=ArithmeticFusedSelectedIndexedTable.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation W:=ArithmeticOffsetSubstitutionSetup.raw_source_bound. Local Abbreviation R:=ArithmeticOffsetSubstitutionSetup.raw_source_table.
Local Abbreviation O:=ArithmeticOffsetSubstitutionSetup.offset_bound. Local Abbreviation Y:=ArithmeticOffsetSubstitutionSetup.offset_syntax. Local Abbreviation U:=ArithmeticOffsetSubstitutionSetup.offset_table.
Definition at_site G X Z P w p N E b c n x fn arg T o u m d g h d0 h0 (M:derives G(ready X))(F:derives G(funded X P w))(cm0:derives G(cm(box w)))(obs0:derives G(models p))
 (B:derives G(book X Z P w(p 29)))(lim:p 30=cap X w)(site:derives G(orig X N E fn arg T o))(owned:derives G(row X Z N E fn(pi(o 0)(o 1))(o 10)))
 (H:derives G(occ X P w N E b c n x fn(o 10)u m))(target:derives G(ent(pars p)d n u m g h))(operand:derives G(ent(pars p)d0(w 3)(w 5)(w 6)(w 7)h0))
 (prices:derives G(Imp(picked(box w)c fn)(request p(w 3)(w 5)(w 6)(o 3)(o 5)))):derives G(request p n u m(o 3)(o 5)).
Proof.
 pose(kids:=and_right _ _ _ (and_right _ _ _ site));pose(left:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ kids))).
 pose(nf0:=ArithmeticFusedZeroHead.first G(obs X)ArithmeticBinaryConstructors.AppNode N fn arg(and_left _ _ _ M)(and_left _ _ _ (and_left _ _ _ site))).
 pose(typing:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ site))));pose(graded:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ site))))).
 pose(pos:=and_right _ _ _ H);pose(st:=and_right _ _ _ (and_left _ _ _ pos));pose(cf:=and_left _ _ _ F);pose(coh:=ArithmeticOffsetSubstitutionSetup.coherence_conditions G P cf).
 pose(shift:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)));pose(depth:=and_left _ _ _ (and_right _ _ _ st)).
 assert(bound:derives G(Le b(ArithmeticOffsetSubstitutionSetup.source_bound P))).
 { eapply transitive;[|eapply and_left;eapply and_right;exact F];eapply transitive;[|exact(ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 typing)];
   eapply right_equality;[apply symmetry;eapply and_left;exact st|apply ArithmeticDigitBounds.extend_left]. }
 pose(sc:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P(w 3)Zero b(w 5)x cf bound(zero _ _)(and_right _ _ _ (and_right _ _ _ F))shift).
 eapply or_elim;[exact(classical G(shape true u))| |].
 - eapply or_elim;[eapply ArithmeticFusedOccurrenceCopyChoice.classify;[apply under;exact cm0|apply under;do 2 eapply and_right;exact pos|apply here]| |].
   + apply false_elim;eapply imp_elim;[do 2 apply under;exact(ArithmeticFusedSelectedQueryLambda.neutral _ _ _ _ _ _ _ _ M site)|apply here].
   + match goal with |-derives (?E0::?K) _=>pose(ch:=here K E0);pose(now:=E0::K)end.
     pose(raw:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ch)));pose(lab:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ch))).
     eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply symmetry;exact raw|apply symmetry;exact lab|apply eq_reflexivity|apply eq_reflexivity|].
     eapply(ArithmeticFusedOccurrenceCopyShiftClosure.forward now Q p(W P)(R P)(O P)(Y P)(U P)(w 3)(w 5)(w 6)(o 3)(o 5)Zero b n x d g h d0(w 7)h0).
     all:try solve[do 2 apply under;first[exact obs0|exact(ArithmeticOffsetSubstitutionSetup.raw_source_model G P cf)|exact(ArithmeticOffsetShiftCoherenceSetup.offset_model G _ coh)|
         exact(ArithmeticOffsetShiftCoherenceSetup.original_model G _ coh)|exact shift|exact operand|exact depth|apply zero]].
     * eapply ArithmeticFactTransport.transport;[|do 2 apply under;exact target];repeat first[split|apply eq_reflexivity|exact raw|exact lab|exact tt].
     * eapply ArithmeticFactTransport.transport;[|do 2 apply under;exact sc];repeat first[split|apply eq_reflexivity|apply symmetry;do 2 apply under;exact depth|exact tt].
     * eapply imp_elim;[do 2 apply under;exact prices|eapply and_left;exact ch].
 - eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[apply under;exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 1 target)|
   apply under;exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 2 target)|apply under;exact(ArithmeticRankedCompactRows.field _ _ _ _ _ _ _ _ 3 target)|].
   eapply ArithmeticFusedOccurrenceCopyCanonicalQuery.at_neutral;[apply under,or_left;exact(ArithmeticFusedSelectedIndexedLookup.at_node G X Z P w p N E b c n x fn(o 10)u m(o 0)(o 1)(o 2)(o 3)(o 4)(o 5)B lim H owned typing graded nf0(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ left))))|apply here].
Qed.
End ArithmeticFusedSelectedIndexedOffer.
Print Assumptions ArithmeticFusedSelectedIndexedOffer.at_site.
