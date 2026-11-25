(** Acyclic carrier selection for the rank-zero structural induction.
    All data ceilings are terms of the two input models and input data.
    The auxiliary table codes occur only at table positions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetLimits ArithmeticSupportedLiftNumerics ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax ArithmeticNormalCallBounds
 ArithmeticFusedOffsetObserver ArithmeticFusedTerminalEnvironment ArithmeticNumericEnvelopes ArithmeticJointWorkerStorage ArithmeticJointWorkerReserve
 ArithmeticFusedZeroBinderBudget ArithmeticUniformRawReplacement ArithmeticFusedZeroApplicationRoom ArithmeticFusedZeroBinderRoom
 ArithmeticFusedZeroApplicationClosure ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticFusedZeroInitialFrame
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameAdvance ArithmeticFusedZeroFrameProvider
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticTypedEnvironmentSyntax ArithmeticJointEnvironment ArithmeticRelativeModelCarrier ArithmeticFusedWorkerRow ArithmeticHereditaryNormalSyntax ArithmeticTypingContext.
Module ArithmeticFusedZeroSelection.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Definition sum:=fold_right Add Zero.
Inductive position (t:term):list term->Type:=
 | first xs:position t (t::xs)
 | further s xs:position t xs->position t (s::xs).
Definition component G xs t (H:position t xs):derives G (Le t (sum xs)).
Proof. induction H as [xs|s xs H IH];[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact IH|apply ArithmeticDigitBounds.extend_left]]. Defined.
Ltac pick := apply component;repeat first [apply first|apply further].
Section Dimensions.
Variables (O K:parameters) (k C n D E L:term).
Let h:=normal_bound O.
Definition old:=sum [ArithmeticFusedOffsetObserver.floor;syntax_bound O;ArithmeticScopeCarrier.scope_limit h;
 ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit h)].
Definition entry:=sum [old;h;k;n;E].
Definition work:=sum [ArithmeticFusedZeroBinderBudget.seed entry h;L;syntax_bound K;normal_bound K;worker_bound K;entry_bound K].
Definition log:=ArithmeticNumericEnvelopes.ambient (ArithmeticFusedZeroInitialFrame.log_start work C D).
Definition base:=Add old (ArithmeticTypedModelSyntax.model_limit work).
Definition data:=ArithmeticJointWorkerReserve.data_limit log h.
Definition helpers:=ArithmeticJointWorkerReserve.helper_limit base log h h.
Definition width:=ArithmeticUniformRawReplacement.size (ArithmeticFusedZeroBinderBudget.data entry h).
Definition terminal_size:=sum [ArithmeticFusedTerminalEnvironment.seed base log h;syntax_bound O;h;
 ArithmeticScopeCarrier.scope_limit (Add h (syntax_bound O));ArithmeticNormalCallBounds.both_head (Add h (syntax_bound O)) (Add h (syntax_bound O));
 width;ArithmeticFusedZeroBinderRoom.worker width;ArithmeticFusedZeroApplicationRoom.worker width].
Definition source_syntax_size:=ArithmeticTypingOffsetLimits.output old h helpers (ArithmeticSupportedLiftNumerics.floor data h).
Definition source_normal_size:=ArithmeticTypingOffsetLimits.output_aux old h helpers (ArithmeticSupportedLiftNumerics.floor data h).
Definition terminal_instance:=ArithmeticTypedModelSyntax.instance terminal_size Zero Zero Zero Zero.
Definition target_size:=sum [ArithmeticFusedOffsetObserver.floor;syntax_bound K;normal_bound K;
 syntax_bound terminal_instance;normal_bound terminal_instance;source_syntax_size;source_normal_size;
 ArithmeticFusedZeroBinderRoom.normal width data;ArithmeticFusedZeroApplicationRoom.normal (Add width data);
 ArithmeticFusedZeroApplicationClosure.capacity terminal_instance;
 ArithmeticPolynomialWorkerScope.capacity width;ArithmeticFusedDomainQuotation.capacity width].
Definition box:=sum [helpers;data;h;ArithmeticJointWorkerStorage.reserved base log h;ArithmeticTypedModelSyntax.storage work].
Definition values (z:nat->term) i:=match i with
 |0=>base|1=>log|2=>h|3=>entry|4=>k|5=>C|6=>n|7=>D|8=>box|9=>old|12=>target_size|15=>terminal_size|_=>z i end.
Definition class_observer z:=ArithmeticFusedOffsetObserver.observer (source_offset (values z)) (z 22) (z 23).
Definition phase z:=layout O (class_observer z) (values z).
Section Tables.
Variables (G:list formula) (z:nat->term).
Let F:=phase z. Let P:=source_offset (values z). Let Q:=target_offset (values z).
Variables (MO:derives G (conditions O))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P)) (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (MS:derives G (conditions (class_observer z))) (MT:derives G (conditions (terminal F))) (MD:derives G (conditions (destination F))).
Definition target_s:derives G (Le target_size (syntax_bound (destination F))).
Proof. exact (ArithmeticTypingOffsetModels.source_target_bound G Q MQ). Defined.
Definition target_n:derives G (Le target_size (normal_bound (destination F))).
Proof. eapply transitive;[exact target_s|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G Q MQ)]. Defined.
Definition terminal_s:derives G (Le terminal_size (syntax_bound (terminal F))).
Proof. apply ArithmeticTypedModelSyntax.syntax_cover. Defined.
Definition terminal_n:derives G (Le terminal_size (normal_bound (terminal F))).
Proof. apply ArithmeticTypedModelSyntax.normal_cover. Defined.
Ltac within_terminal := unfold terminal_size;pick.
Ltac within_target := unfold target_size;pick.
Ltac at_terminal C := eapply transitive;[|exact C];within_terminal.
Ltac at_target C := eapply transitive;[|exact C];within_target.
Definition ready_phase:ready G F.
Proof.
 intro i;destruct i.
 - exact MO.
 - exact MS.
 - exact MT.
 - exact MD.
 - exact MP.
 - exact MQ.
 - at_terminal terminal_s.
 - at_terminal terminal_n.
 - at_target target_s.
 - at_target target_n.
 - apply reflexive.
 - apply reflexive.
 - apply reflexive.
 - apply reflexive.
 - apply reflexive.
 - apply reflexive.
 - apply ArithmeticSupportedLiftNumerics.data_seed.
 - apply ArithmeticSupportedLiftNumerics.data_seed.
 - apply ArithmeticSupportedLiftNumerics.typing_capacity;[exact MQ|apply reflexive|apply reflexive|apply reflexive|apply reflexive].
 - eapply transitive;[|exact terminal_s];eapply (transitive _ _ (ArithmeticFusedTerminalEnvironment.seed base log h) _);[|unfold terminal_size;pick].
   apply ArithmeticAdditionCancellation.extend_right.
 - eapply (transitive _ _ (ArithmeticFusedTerminalEnvironment.seed base log h) _);[|unfold terminal_size;pick];apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[|exact terminal_n];eapply (transitive _ _ (ArithmeticFusedTerminalEnvironment.seed base log h) _);[|unfold terminal_size;pick].
   apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|apply ArithmeticTypedModelSyntax.entry_cover];eapply (transitive _ _ (ArithmeticFusedTerminalEnvironment.seed base log h) _);[|unfold terminal_size;pick].
   apply ArithmeticAdditionCancellation.extend_right.
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticDigitBounds.extend_left.
 - at_terminal terminal_s.
 - at_terminal terminal_n.
 - at_terminal terminal_s.
 - change (derives G (Le width terminal_size));within_terminal.
 - change (derives G (Le (ArithmeticFusedZeroBinderRoom.worker width) terminal_size));within_terminal.
 - at_target target_n.
 - change (derives G (Le (ArithmeticFusedZeroApplicationRoom.worker width) terminal_size));within_terminal.
 - at_target target_n.
 - at_target target_s.
 - at_target target_n.
 - at_target target_s.
 - at_target target_n.
 - at_target target_s.
 - at_target target_n.
 - apply reflexive.
Defined.
Definition wf_at G0 P0 Q0 l Gamma (M0:derives G0 (conditions P0)) (MQ0:derives G0 (ArithmeticTypingOffsetSetup.conditions Q0))
 (CS:derives G0 (Le (syntax_bound P0) (ArithmeticTypingOffsetParameters.src_bound Q0)))
 (CN:derives G0 (Le (normal_bound P0) (ArithmeticTypingOffsetParameters.src_bound Q0)))
 (Z:derives G0 (ArithmeticFusedWorkerRow.wf P0 l Gamma)):
 derives G0 (ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux Q0) (Succ (ArithmeticTypingOffsetParameters.src_bound Q0)) ArithmeticNormalizedProgram.Wf [l;Gamma]).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Wf [l;Gamma]);
 [exact CN|exact CS|exact (original_model _ _ M0)|exact (ArithmeticTypingOffsetSetup.source_original _ _ MQ0)|
 exact (normal_model _ _ M0)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ MQ0)|exact Z]. Defined.
Definition supplied_phase (MK:derives G (conditions K)) (WO:derives G (ArithmeticFusedWorkerRow.wf O k C))
 (WK:derives G (ArithmeticFusedWorkerRow.wf K n D)):supplied G O (class_observer z) (values z).
Proof.
 intro i;destruct i.
 - apply ArithmeticNumericEnvelopes.ambient_small.
 - apply ArithmeticAdditionCancellation.extend_right.
 - unfold needs;change (derives G (Le old entry));unfold entry;pick.
 - change (derives G (Le (syntax_bound O) old));unfold old;pick.
 - change (derives G (Le (ArithmeticScopeCarrier.scope_limit h) old));unfold old;pick.
 - change (derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit h)) old));unfold old;pick.
 - change (derives G (Le (ArithmeticFusedTerminalEnvironment.seed base log h) terminal_size));within_terminal.
 - apply (wf_at G O P k C MO MP);[change (derives G (Le (syntax_bound O) old));unfold old;pick|apply ArithmeticScopeCarrier.carrier_bound;change (derives G (Le (ArithmeticScopeCarrier.scope_limit h) old));unfold old;pick|exact WO].
 - apply (wf_at G K Q n D MK MQ);[change (derives G (Le (syntax_bound K) target_size));within_target|change (derives G (Le (normal_bound K) target_size));within_target|exact WK].
 - eapply transitive;[|exact (ArithmeticTypingOffsetSetup.wf_head_capacity _ Q MQ)].
   unfold ArithmeticFusedZeroFrameAdvance.wflimit,ArithmeticNormalizedProgram.query,ArithmeticCheckerProgram.invoke.
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone;[|apply ArithmeticStructuralCallBounds.pair_monotone;[|apply reflexive]]];apply ArithmeticSupportedLiftNumerics.data_context;exact MQ.
 - change (derives G (Le helpers box));unfold box;pick.
 - change (derives G (Le data box));unfold box;pick.
 - change (derives G (Le h box));unfold box;pick.
 - change (derives G (Le (ArithmeticJointWorkerStorage.reserved base log h) box));unfold box;pick.
Defined.
Definition covering R V J I:derives G (ArithmeticFusedTerminalEnvironment.covers K (ArithmeticTypedModelSyntax.instance work R V J I)).
Proof. apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];unfold work;pick|].
 apply and_intro;[change (derives G (Le (worker_bound K) work));unfold work;pick|].
 apply and_intro;[eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];unfold work;pick|
 eapply transitive;[|apply ArithmeticTypedModelSyntax.entry_cover];unfold work;pick]. Defined.
Definition selected_within e t A R V J I (MK:derives G (conditions K)) (WK:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (W:derives G (ArithmeticTypedModelSyntax.point work R V J I)) (store:forall x,In x [R;V;J;I]->derives G (Le x (ArithmeticTypedModelSyntax.storage work)))
 (BE:derives G (Le e E)) (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D e)):derives G (result F k C t A n D e).
Proof.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ k C t A (normal_model _ _ MO) TY) as WO.
 pose proof (supplied_phase MK WO WK) as HS.
 apply (ArithmeticFusedZeroInitialFrame.total G O (class_observer z) K (values z) ready_phase HS work R V J I L e t A).
 - exact MK.
 - change (derives G (Le (syntax_bound K) target_size));within_target.
 - change (derives G (Le (normal_bound K) target_size));within_target.
 - exact W.
 - apply reflexive.
 - apply ArithmeticDigitBounds.extend_left.
 - change (derives G (Le (ArithmeticFusedZeroBinderBudget.seed entry h) work));unfold work;pick.
 - change (derives G (Le k entry));unfold entry;pick.
 - change (derives G (Le n entry));unfold entry;pick.
 - eapply transitive;[exact BE|change (derives G (Le E entry));unfold entry;pick].
 - change (derives G (Le L work));unfold work;pick.
 - apply (ArithmeticFusedTerminalEnvironment.environment G O K _ K L Zero k C n D e MK (ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ W) (covering R V J I) EG).
 - intros x HX;eapply transitive;[exact (store x HX)|change (derives G (Le (ArithmeticTypedModelSyntax.storage work) box));unfold box;pick].
 - exact TY.
 - exact NF.
Defined.
Definition selected_total t A R V J I (MK:derives G (conditions K)) (WK:derives G (ArithmeticFusedWorkerRow.wf K n D))
 (W:derives G (ArithmeticTypedModelSyntax.point work R V J I)) (store:forall x,In x [R;V;J;I]->derives G (Le x (ArithmeticTypedModelSyntax.storage work)))
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (EG:derives G (ArithmeticJointEnvironment.environment O K K L Zero k C n D E)):derives G (result F k C t A n D E).
Proof. exact (selected_within E t A R V J I MK WK W store (reflexive G E) TY NF EG). Defined.
End Tables.
End Dimensions.
End ArithmeticFusedZeroSelection.
Print Assumptions ArithmeticFusedZeroSelection.ready_phase.
Print Assumptions ArithmeticFusedZeroSelection.selected_total.
