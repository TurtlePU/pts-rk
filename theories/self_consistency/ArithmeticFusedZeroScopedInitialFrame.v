(** Enter the literal rank-zero induction at a root already well formed in
    the target output model. Actual supported environment rows are consumed
    directly; their typings need not belong to the older target source table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairEnvelope
 ArithmeticNumericEnvelopes ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypedDestinationCarriers
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticScopeCarrier ArithmeticJointEnvironment
 ArithmeticHereditaryProgram ArithmeticDiscreteOrder ArithmeticSupportedLiftReserve ArithmeticSupportedEnvironmentInitial ArithmeticJointWorkerState ArithmeticJointWorkerReserve ArithmeticJointFrameInitial ArithmeticFusedWorkerRow
 ArithmeticFusedZeroBinderBudget ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroTotality.
From PTSrk.SelfConsistency Require Import ArithmeticFusedZeroInitialFrame ArithmeticTypedOffsetPrefixRebase
 ArithmeticTypedOffsetPrefix ArithmeticSupportedEnvironmentSyntax ArithmeticEquality.
Module ArithmeticFusedZeroScopedInitialFrame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Import ArithmeticEquality.ArithmeticEquality.
Local Abbreviation fields:=ArithmeticFusedZeroInitialFrame.fields.
Local Abbreviation log_start:=ArithmeticFusedZeroInitialFrame.log_start.
Local Abbreviation numerical:=ArithmeticFusedZeroInitialFrame.numerical.
Section Initial.
Variables (G:list formula) (O S:parameters) (a:nat->term)
 (M:ready G (layout O S a)) (H:supplied_scoped G O S a).
Let F:=layout O S a.
Definition initial W R V J I L E (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (destination F) (a 6) (a 7)))
 (EG:derives G (ArithmeticSupportedEnvironmentSyntax.environment O (source_offset a) (target_offset a)
 (ArithmeticTypedModelSyntax.instance W R V J I) L Zero (a 4) (a 5) (a 6) (a 7) Zero (a 4) (a 5) (a 6) (a 7) E)):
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
 - apply and_intro;[exact N|apply and_intro;[apply reflexive|]].
   apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply and_intro;[apply ArithmeticDigitBounds.extend_left|]].
   apply and_intro;[apply symmetry;apply arithmetic,addition_zero|].
   apply and_intro;[apply symmetry;apply arithmetic,addition_zero|apply and_intro].
   + exact (ArithmeticTypedOffsetPrefix.initial G _ (a 4) (a 5) MP (H SourceWf)).
   + exact (ArithmeticTypedOffsetPrefixRebase.initial G _ (a 6) (a 7) MQ (H TargetWf) WF).
 - apply and_intro;[exact (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MK)|apply and_intro].
   + exact EG.
   + apply and_intro;[exact (ArithmeticFusedZeroBinderBudget.init_reserve _ _ _ _ _ _ _ _ RES)|apply and_intro].
     * exact (ArithmeticFusedZeroBinderBudget.initial _ _ _ _ _ BN BK BE).
     * apply and_intro;[|exact WF].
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
Definition total W R V J I L E t A (MK:derives G (ArithmeticTypedModelSyntax.point W R V J I))
 (LG:derives G (Le (ArithmeticNumericEnvelopes.ambient (log_start W (a 5) (a 7))) (a 1)))
 (BC:derives G (Le (ArithmeticTypedModelSyntax.model_limit W) (a 0)))
 (RES:derives G (Le (ArithmeticFusedZeroBinderBudget.seed (a 3) (a 2)) W))
 (BK:derives G (Le (a 4) (a 3))) (BN:derives G (Le (a 6) (a 3))) (BE:derives G (Le E (a 3))) (BL:derives G (Le L W))
 (WF:derives G (ArithmeticFusedWorkerRow.wf (destination F) (a 6) (a 7)))
 (EG:derives G (ArithmeticSupportedEnvironmentSyntax.environment O (source_offset a) (target_offset a)
 (ArithmeticTypedModelSyntax.instance W R V J I) L Zero (a 4) (a 5) (a 6) (a 7) Zero (a 4) (a 5) (a 6) (a 7) E))
 (storage:forall x, In x [R;V;J;I]->derives G (Le x (box F)))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing O (a 4) (a 5) t A))
 (nf:derives G (ArithmeticHereditaryNormalSyntax.normal O (a 4) t)):
 derives G (result F (a 4) (a 5) t A (a 6) (a 7) E).
Proof.
 pose (v:=fields (ArithmeticTypedModelSyntax.instance W R V J I) (a 5) L (a 6) (a 7) E).
 pose proof (initial W R V J I L E MK LG BC RES BK BN BE BL WF EG) as Z.
 apply (ArithmeticFusedZeroTotality.total_scoped G O S a M H v (a 4) (a 5) t A).
 - apply (bounded_fields v (a 4) (a 5) Z).
   intros i lo hi;destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;apply storage;cbn [In fields v];auto.
 - exact ty.
 - exact (normalized _ _ nf).
 - exact Z.
Defined.
End Initial.
End ArithmeticFusedZeroScopedInitialFrame.
Print Assumptions ArithmeticFusedZeroScopedInitialFrame.initial.
Print Assumptions ArithmeticFusedZeroScopedInitialFrame.total.
