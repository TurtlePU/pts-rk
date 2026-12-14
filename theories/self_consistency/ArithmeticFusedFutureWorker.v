(** Enter the actual zero-worker induction with already supported entries.
    An atomic computed sibling needs earlier scope and two simultaneous
    shifts. Its auxiliary typing may live only in the final prefix table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairEnvelope
 ArithmeticNumericEnvelopes ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypedDestinationCarriers
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticScopeCarrier ArithmeticJointEnvironment
 ArithmeticHereditaryProgram ArithmeticDiscreteOrder ArithmeticSupportedLiftReserve ArithmeticSupportedEnvironmentInitial ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointFrameInitial ArithmeticFusedWorkerRow
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroTotality ArithmeticFusedZeroInitialFrame ArithmeticSupportedEnvironmentSyntax ArithmeticPrefixTypingSupport ArithmeticFusedFutureEntry ArithmeticFusedFutureTyping
 ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup.
Module ArithmeticFusedFutureWorker.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation fields:=ArithmeticFusedZeroInitialFrame.fields.
Local Abbreviation log_start:=ArithmeticFusedZeroInitialFrame.log_start.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation readout:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation supported:=ArithmeticSupportedEnvironmentSyntax.environment.
Local Abbreviation joined:=ArithmeticSupportedEnvironmentSyntax.witness.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition computed_entry G P Q K m C n D E i A u V L (M:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (B:derives G (Le L (ArithmeticTypingOffsetParameters.src_bound Q))) (BU:derives G (Le u L)) (BV:derives G (Le V L))
 (SU:derives G (scope Q n u)) (SV:derives G (scope Q n V))
 (EG:derives G (ArithmeticTypedEnvironmentSyntax.get K E i u)) (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced K Zero n E A V))
 (F:derives G (future Q (readout Q) n D u V)) (NL:derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda u))):
 derives G (joined P Q K L Zero m C n D Zero n D E i A).
Proof.
 eapply (ArithmeticSupportedEnvironmentSyntax.witness_intro _ P Q K L Zero m C n D Zero n D E i A u V);[exact BU|exact BV|].
 apply and_intro;[exact EG|apply and_intro;[exact R|apply and_intro]].
 - eapply ArithmeticPrefixTypingSupport.computed;[exact M|eapply transitive;[exact BU|exact B]|eapply transitive;[exact BV|exact B]|exact SU|exact SV|exact F].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact NL|apply here].
Defined.
Section Initial.
Variables (G:list formula) (O S:parameters) (a:nat->term) (M:ready G (layout O S a)) (H:supplied G O S a).
Let F:=layout O S a.
Definition initialize W R V J I L E
 (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (EG:derives G (supported O (source_offset a) (target_offset a) (ArithmeticTypedModelSyntax.instance W R V J I) L Zero (a 4) (a 5) (a 6) (a 7) Zero (a 4) (a 5) (a 6) (a 7) E)):
 derives G (state F (fields (ArithmeticTypedModelSyntax.instance W R V J I) (a 5) L (a 6) (a 7) E) (a 4) (a 5)).
Proof.
 pose (K:=ArithmeticTypedModelSyntax.instance W R V J I).
 assert (SB:derives G (Le (syntax_bound K) (a 0))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact BC]).
 assert (MB:derives G (Le (normal_bound K) (a 0))) by
 (eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|exact BC]).
 assert (IB:derives G (Le (entry_bound K) (a 0))) by
 (eapply transitive;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]|exact BC]).
 pose proof (ArithmeticFusedZeroInitialFrame.numerical G K _ _ (a 2) _ _ LG SB MB IB) as N.
 pose proof (M source_offsets) as MP. pose proof (M target_offsets) as MQ.
 apply and_intro.
 - eapply (ArithmeticJointFrameInitial.initialize G _ _ K);[exact N|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact MP|exact MQ|exact (H SourceWf)|exact (H TargetWf)].
 - apply and_intro;[exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MK)|apply and_intro].
   + exact EG.
   + apply and_intro;[exact (ArithmeticFusedZeroBinderBudget.init_reserve _ _ _ _ _ _ _ _ RES)|apply and_intro].
     * exact (ArithmeticFusedZeroBinderBudget.initial _ _ _ _ _ BN BK BE).
     * apply and_intro;[|exact (ArithmeticFusedZeroInitialFrame.wellformed G O S a M H)].
       eapply transitive;[exact BL|eapply (ArithmeticJointWorkerReserve.field_limit G (a 1) Zero (a 2) (log_start W (a 5) (a 7)) W)].
       -- apply ArithmeticOrderDeductions.zero.
       -- exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ N).
       -- exact (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ N).
Defined.
Definition total W R V J I L E t A (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (EG:derives G (supported O (source_offset a) (target_offset a) (ArithmeticTypedModelSyntax.instance W R V J I) L Zero (a 4) (a 5) (a 6) (a 7) Zero (a 4) (a 5) (a 6) (a 7) E))
 (storage:forall x, In x [R;V;J;I]->derives G (Le x (box F)))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing O (a 4) (a 5) t A))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal O (a 4) t)):
 derives G (result F (a 4) (a 5) t A (a 6) (a 7) E).
Proof.
 pose (v:=fields (ArithmeticTypedModelSyntax.instance W R V J I) (a 5) L (a 6) (a 7) E).
 pose proof (initialize W R V J I L E MK LG BC RES BK BN BE BL EG) as Z.
 apply (ArithmeticFusedZeroTotality.total G O S a M H v (a 4) (a 5) t A).
 - apply (ArithmeticFusedZeroInitialFrame.bounded_fields G O S a H v (a 4) (a 5) Z).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In fields v];auto.
 - exact ty.
 - exact (ArithmeticFusedZeroInitialFrame.normalized G O S a M _ _ nf).
 - exact Z.
Defined.
End Initial.
End ArithmeticFusedFutureWorker.
Print Assumptions ArithmeticFusedFutureWorker.computed_entry.
Print Assumptions ArithmeticFusedFutureWorker.total.
