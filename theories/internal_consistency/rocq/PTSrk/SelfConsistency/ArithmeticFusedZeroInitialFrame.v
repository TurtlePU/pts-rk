(** Enter the rank-zero finite-table induction from the literal joint
    environment at depth zero. The worker and the previously typed images
    may be observed in different models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairEnvelope
 ArithmeticNumericEnvelopes ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypedDestinationCarriers
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticScopeCarrier ArithmeticJointEnvironment
 ArithmeticHereditaryProgram ArithmeticDiscreteOrder ArithmeticSupportedLiftReserve ArithmeticSupportedEnvironmentInitial ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointFrameInitial ArithmeticFusedWorkerRow
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroTotality.
Module ArithmeticFusedZeroInitialFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Definition log_start W C D:=ArithmeticNumericEnvelopes.ambient (Add W (Add C D)).
Definition fields K C L n D E i:=match i with
 |0=>syntax_bound K|1=>normal_bound K|2=>worker_bound K|3=>entry_bound K
 |4=>syntax_table K|5=>normal_table K|6=>worker_table K|7=>entry_table K|8=>Zero
 |9=>log_start (worker_bound K) C D|10=>Add C D|11=>L|12=>n|13=>D|_=>E end.
Definition envelope_below G x y (H:derives G (Le x y)):derives G (ArithmeticPairEnvelope.envelope (ArithmeticNumericEnvelopes.ambient y) x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact H|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition numerical G K B b h C D
 (L:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start (worker_bound K) C D)) b))
 (S:derives G (Le (syntax_bound K) B)) (N:derives G (Le (normal_bound K) B)) (I:derives G (Le (entry_bound K) B)):
 derives G (ArithmeticJointWorkerState.state K B b h Zero (log_start (worker_bound K) C D) (Add C D)).
Proof.
 apply ArithmeticJointFrameInitial.numerical;[apply ArithmeticNumericEnvelopes.ambient_small| | | |exact S|exact N|exact I].
 - eapply transitive;[apply ArithmeticNumericEnvelopes.value_envelope|apply ArithmeticExponentLaws.monotone;exact L].
 - apply envelope_below,ArithmeticAdditionCancellation.extend_right.
 - apply envelope_below,ArithmeticDigitBounds.extend_left.
Defined.
Section Initial.
Variables (G:list formula) (O S T:parameters) (a:nat->term) (M:ready G (layout O S a)) (H:supplied G O S a).
Let F:=layout O S a.
Definition wellformed:derives G (ArithmeticFusedWorkerRow.wf (destination F) (a 6) (a 7)).
Proof.
 pose (Q:=target_offset a).
 pose proof (M target_offsets) as MQ.
 pose proof (ArithmeticTypingOffsetModels.source_target_bound G Q MQ) as CQ.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Wf [a 6;a 7]).
 - eapply transitive;[exact CQ|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G Q MQ)].
 - exact CQ.
 - exact (ArithmeticTypingOffsetSetup.source_original G Q MQ).
 - exact (ArithmeticTypingOffsetModels.target_original G Q MQ).
 - exact (ArithmeticTypingOffsetSetup.source_auxiliary G Q MQ).
 - exact (ArithmeticTypingOffsetSetup.target_auxiliary G Q MQ).
 - exact (H TargetWf).
Defined.
Definition initial W R V J I L E (MT:derives G (conditions T))
 (SN:derives G (Le (syntax_bound T) (a 12))) (NN:derives G (Le (normal_bound T) (a 12)))
 (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (EG:derives G (ArithmeticJointEnvironment.environment O (ArithmeticTypedModelSyntax.instance W R V J I) T L Zero (a 4) (a 5) (a 6) (a 7) E)):
 derives G (state F (fields (ArithmeticTypedModelSyntax.instance W R V J I) (a 5) L (a 6) (a 7) E) (a 4) (a 5)).
Proof.
 pose (K:=ArithmeticTypedModelSyntax.instance W R V J I).
 assert (SB:derives G (Le (syntax_bound K) (a 0))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact BC]).
 assert (MB:derives G (Le (normal_bound K) (a 0))) by
 (eapply transitive;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|exact BC]).
 assert (IB:derives G (Le (entry_bound K) (a 0))) by
 (eapply transitive;[eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]|exact BC]).
 pose proof (numerical G K _ _ (a 2) _ _ LG SB MB IB) as N.
 pose proof (M source_offsets) as MP. pose proof (M target_offsets) as MQ.
 apply and_intro.
 - eapply (ArithmeticJointFrameInitial.initialize G _ _ K);[exact N|apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|exact MP|exact MQ|exact (H SourceWf)|exact (H TargetWf)].
 - apply and_intro;[exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MK)|apply and_intro].
   + eapply (ArithmeticSupportedEnvironmentInitial.initialize G O T (source_offset a) (target_offset a) K);[|exact EG].
     apply and_intro;[exact (M origin_model)|apply and_intro;[exact MT|apply and_intro;[exact MP|apply and_intro;[exact MQ|]]]].
     apply and_intro;[exact (H OldSyntax)|apply and_intro;[exact (ArithmeticScopeCarrier.carrier_bound G _ _ (H OldScope))|apply and_intro;[exact SN|exact NN]]].
   + apply and_intro;[exact (ArithmeticFusedZeroBinderBudget.init_reserve _ _ _ _ _ _ _ _ RES)|apply and_intro].
     * exact (ArithmeticFusedZeroBinderBudget.initial _ _ _ _ _ BN BK BE).
     * apply and_intro;[|exact wellformed].
       eapply transitive;[exact BL|eapply (ArithmeticJointWorkerReserve.field_limit G (a 1) Zero (a 2) (log_start W (a 5) (a 7)) W)].
       -- apply ArithmeticOrderDeductions.zero.
       -- exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ N).
       -- exact (ArithmeticJointWorkerState.worker _ _ _ _ _ _ _ _ N).
Defined.
Definition bounded_fields v k C (Z:derives G (state F v k C))
 (tables:forall i,4<=i->i<8->derives G (Le (v i) (box F))):
 forall i,i<15->derives G (Le (v i) (box F)).
Proof.
 pose proof (ArithmeticFusedZeroFrameBounds.numerical _ _ _ _ _ Z) as NU.
 pose proof (within _ _ _ _ _ Z) as D.
 pose proof (ArithmeticJointWorkerState.helpers _ _ _ _ _ _ _ _ NU) as HH.
 pose proof (ArithmeticSupportedLiftReserve.helper_monotone G (base F) (logarithm F) (depth F) (v 8) (depth F) D) as LI.
 pose proof (transitive _ _ _ _ LI (H HelpersBox)) as BH. pose proof (H DataBox) as BD.
 pose proof (local_worker _ _ _ _ _ Z) as WW. pose proof (transitive _ _ _ _ WW BD) as WB.
 intros i Hi;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];try lia;try (apply tables;lia).
 - eapply transitive;[eapply and_left;exact HH|exact BH].
 - eapply transitive;[eapply and_left;eapply and_right;exact HH|exact BH].
 - exact WB.
 - eapply transitive;[do 2 eapply and_right;exact HH|exact BH].
 - eapply transitive;[exact D|exact (H DepthBox)].
 - eapply transitive;[eapply ArithmeticJointWorkerReserve.logarithm_limit;[exact D|exact (ArithmeticJointWorkerState.logarithm _ _ _ _ _ _ _ _ NU)]|exact BD].
 - exact (transitive _ _ _ _ (local_context _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (entry_bound_data _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (target_scope_bound _ _ _ _ _ Z) BD).
 - exact (transitive _ _ _ _ (target_context_bound _ _ _ _ _ Z) BD).
 - eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
     [v 12;k;v 14] 2 (and_left _ _ _ (environment _ _ _ _ _ Z)))|exact WB].
Defined.
Definition normalized n t (N:derives G (ArithmeticHereditaryNormalSyntax.normal O n t)):
 derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) n t).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [n;t]);
 [exact (M source_normal)|exact (M source_syntax)|exact (original_model _ _ (M origin_model))|exact (original_model _ _ (M terminal_model))|
 exact (normal_model _ _ (M origin_model))|exact (normal_model _ _ (M terminal_model))|exact N]. Defined.
Definition total W R V J I L E t A (MT:derives G (conditions T))
 (SN:derives G (Le (syntax_bound T) (a 12))) (NN:derives G (Le (normal_bound T) (a 12)))
 (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (EG:derives G (ArithmeticJointEnvironment.environment O (ArithmeticTypedModelSyntax.instance W R V J I) T L Zero (a 4) (a 5) (a 6) (a 7) E))
 (storage:forall x, In x [R;V;J;I]->derives G (Le x (box F)))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing O (a 4) (a 5) t A))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal O (a 4) t)):
 derives G (result F (a 4) (a 5) t A (a 6) (a 7) E).
Proof.
 pose (v:=fields (ArithmeticTypedModelSyntax.instance W R V J I) (a 5) L (a 6) (a 7) E).
 pose proof (initial W R V J I L E MT SN NN MK LG BC RES BK BN BE BL EG) as Z.
 apply (ArithmeticFusedZeroTotality.total G O S a M H v (a 4) (a 5) t A).
 - apply (bounded_fields v (a 4) (a 5) Z).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In fields v];auto.
 - exact ty.
 - exact (normalized _ _ nf).
 - exact Z.
Defined.
End Initial.
End ArithmeticFusedZeroInitialFrame.
Print Assumptions ArithmeticFusedZeroInitialFrame.initial.
Print Assumptions ArithmeticFusedZeroInitialFrame.total.
