(** Join the compact outputs with the two raw source observations in the
    caller's destination table. The comparison uses only operational rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedOuterReadback ArithmeticTypedSourceTransfer ArithmeticSourceTypedEndpoint ArithmeticSelectedCodomainLeaves ArithmeticOuterCodomainVariable
 ArithmeticFusedOuterSourceTrace ArithmeticFusedOuterSourceSorted ArithmeticFusedOuterEndpointPacket ArithmeticFusedOuterSourceSelect
 ArithmeticFusedOuterRootOutput ArithmeticFusedOuterSourceSortedRoot ArithmeticFusedFutureFrameEntries ArithmeticWorkerConstructionSetup
 ArithmeticSingleModelSelection ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticFusedEnvironmentWidth ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticFusedZeroFrameProvider.
Module ArithmeticFusedOuterSourceAlign.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero). Local Abbreviation srt:=(unary TSort).
Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced. Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation act:=ArithmeticParallelPassObservation.actual. Local Abbreviation cert:=ArithmeticFusedOuterSourceTrace.certificate.
Local Abbreviation joint:=ArithmeticFusedOuterSourceTrace.joint. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)). Local Abbreviation eout:=ArithmeticFusedOuterSourceSelect.output.
Definition simulation G K q n E t U:=forall J f,mv G J f->forall raw compact seen,
 derives J (sub (ren f q)(rn f t)(rn f U)raw)->derives J (act (ren f q)(rn f n) raw seen)->
 derives J (rep (rename_parameters f K)one(rn f n)(rn f E)(rn f t)compact)->derives J (Eq seen compact).
Definition identify G K q n E t U seen compact (trace:derives G (cert q n t U seen))
 (row:derives G (rep K one n E t compact))(sim:simulation G K q n E t U):derives G (Eq seen compact).
Proof.
 eapply ArithmeticFusedOuterSourceTrace.open_raw;[exact trace|];intros J f move raw bound subst pass.
 pose proof (move _ row) as r;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in r.
 exact (sim J f move raw (rn f compact)(rn f seen) subst pass r).
Defined.
Definition moved G J f K q n E t U (m:mv G J f)(sim:simulation G K q n E t U):
 simulation J (rename_parameters f K)(ren f q)(rn f n)(rn f E)(rn f t)(rn f U).
Proof.
 intros C g move raw compact seen subst pass row.
 rewrite ArithmeticSingleModelSelection.model_comp,!ArithmeticEquality.rename_term_comp in row.
 eapply (sim C (fun i=>g(f i))(ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m move) raw compact seen);[| |exact row].
 - unfold sub,ren,ArithmeticParallelPassViewSyntax.contracted in *;rewrite !ArithmeticEquality.rename_term_comp in subst;exact subst.
 - unfold act,ren,ArithmeticParallelPassObservation.actual in *;rewrite !ArithmeticEquality.rename_term_comp in pass;exact pass.
Defined.
Definition target (both:bool) P n D u z c:=if both then typed P n D u z c else sorted P n D z c.
Definition sort_transfer G P Q n D x z c (i:derives G (inc P Q))(eq:derives G (Eq z x))(wf:derives G (sorted P n D x c)):
 derives G (sorted Q n D z c).
Proof.
 pose (ty:=ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.Typing [n;D;x;srt c] i (and_left _ _ _ wf)).
 pose (nf:=ArithmeticTypedSourceTransfer.auxiliary G P Q ArithmeticNormalizedProgram.Normal [n;x] i (and_right _ _ _ wf)).
 pose (re:=symmetry _ _ _ eq);apply and_intro;eapply ArithmeticFactTransport.transport;[|exact ty| |exact nf];
 repeat first [split|apply eq_reflexivity|exact re|exact tt].
Defined.
Definition finish both G s Q q n D E t B U u z c (cover:derives G (inc (interpretation s) Q))
 (observed:derives G (joint q n t B U u z))(outputs:derives G (eout both s n D E t B c))
 (body:if both then simulation G (K s) q n E t U else unit)(class:simulation G (K s) q n E B U):
 derives G (target both Q n D u z c).
Proof.
 destruct both;unfold target,eout in *.
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact outputs];unfold ArithmeticQuantifierBlocks.raise.
   rewrite ArithmeticSourceTypedEndpoint.typed_ren.
   match goal with |-derives (?F::?C) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 (ArithmeticFusedEnvironmentWidth.limit (bound s)) G F);pose (pair:=here C F) end.
   pose proof (move _ observed) as traces;rewrite ArithmeticFusedOuterSourceTrace.joint_ren in traces.
   pose proof (move _ cover) as inc0;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc0.
   eapply ArithmeticFusedOuterReadback.typed;[exact inc0| | |exact (and_right _ _ _ (and_right _ _ _ pair))].
   + eapply identify;[exact (and_left _ _ _ (and_right _ _ _ traces))|exact (and_left _ _ _ pair)|eapply moved;[exact move|exact body]].
   + eapply identify;[exact (and_right _ _ _ (and_right _ _ _ traces))|exact (and_left _ _ _ (and_right _ _ _ pair))|eapply moved;[exact move|exact class]].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1);[|exact outputs];unfold ArithmeticQuantifierBlocks.raise.
   rewrite ArithmeticOuterCodomainVariable.sorted_ren.
   match goal with |-derives (?F::?C) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 1 (ArithmeticFusedEnvironmentWidth.limit (bound s)) G F);pose (pair:=here C F) end.
   pose proof (move _ observed) as traces;rewrite ArithmeticFusedOuterSourceTrace.joint_ren in traces.
   pose proof (move _ cover) as inc0;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc0.
   eapply sort_transfer;[exact inc0| |exact (and_right _ _ _ pair)].
   eapply identify;[exact (and_right _ _ _ (and_right _ _ _ traces))|exact (and_left _ _ _ pair)|eapply moved;[exact move|exact class]].
Defined.
End ArithmeticFusedOuterSourceAlign.
Print Assumptions ArithmeticFusedOuterSourceAlign.finish.
