(** A captured body enters the constructed zero induction at the current
    target prefix. Original typing supplies its small source Wf; actual
    physical numerics pay the prefix, terminal model and binder provider. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax
 ArithmeticWorkerConstructionSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetLimitMonotonicity ArithmeticSupportedLiftNumerics ArithmeticSupportedPrefixCapacity ArithmeticRelativeModelCarrier ArithmeticTypingContext
 ArithmeticJointWorkerStorage ArithmeticJointFrameSyntax ArithmeticBinderPrefixes ArithmeticFusedFutureRebase ArithmeticFusedFutureFrameAnchor
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureMapChoice ArithmeticFusedFutureCompactChoice
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedCapturedNumerics ArithmeticFusedReentryCarrier
 ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider
 ArithmeticFusedZeroFrameAdvance ArithmeticFusedZeroPrefixReady ArithmeticFusedZeroPrefixInitial ArithmeticFusedZeroCompactResult ArithmeticTypedReplacementSyntax ArithmeticJointWorkerData
 ArithmeticFusedClosureEnvironment ArithmeticFusedClosureBudget ArithmeticFusedClosureBinderBudget ArithmeticFusedAtomicAppendBudget ArithmeticSupportedAtomicSource
 ArithmeticSupportedEnvironmentSyntax ArithmeticScopeCarrier ArithmeticRawNormalRecoverySyntax ArithmeticFusedWorkerRow ArithmeticSupportedLiftActions ArithmeticFusedZeroSelectionActions
 ArithmeticFusedLambdaRankRecovery ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelResetGrade
 ArithmeticTypedDestinationCarriers ArithmeticHereditaryProgram ArithmeticFusedTerminalEnvironment.
Module ArithmeticFusedCapturedPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module E:=ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module B:=ArithmeticFusedFutureBinderChoice.ArithmeticFusedFutureBinderChoice.
Module V:=ArithmeticFusedFutureObserverChoice.ArithmeticFusedFutureObserverChoice.
Module Z:=ArithmeticFusedCapturedNumerics.ArithmeticFusedCapturedNumerics.
Module P:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (E.worker s)).
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition source O s v R N p:=ArithmeticSupportedLiftNumerics.selected (ArithmeticFusedZeroSelection.old O) R N
 (normal_bound O) (Z.helpers O s v) (Z.data O s v) p.
Definition target s v:=ArithmeticTypingOffsetReamount.at_amount (E.target s) (E.remaining v) (E.insertion v).
Definition box O s v:=sum [Z.helpers O s v;Z.data O s v;normal_bound O;
 ArithmeticJointWorkerStorage.reserved (Z.base s) (Z.log s v) (normal_bound O);
 syntax_table (K s);normal_table (K s);worker_table (K s);entry_table (K s)].
Definition phase O s v k C Rs Ns p Rt Nt Wt It:=ArithmeticFusedZeroPrefixReady.family O (E.interpretation s)
 (source O s v Rs Ns p) (target s v) (Z.carrier s) (Z.base s) (Z.log s v) (normal_bound O)
 (Z.entry s) k C (E.depth v) (E.context v) (box O s v) Rt Nt Wt It.
Definition fields s v C Env:=ArithmeticFusedZeroPrefixInitial.restart_fields (K s)
 (ArithmeticFusedAtomicAppendBudget.budget (E.bound s)) (ArithmeticJointWorkerData.logarithm (E.clock v))
 (Add C (E.context v)) (E.depth v) (E.context v) Env.
Definition answer O s v k C Env t A:=ArithmeticTypedReplacementSyntax.result (E.interpretation s) (E.interpretation s)
 (Z.width O s) (worker_bound (K s)) (worker_table (K s)) Zero k C (E.depth v) (E.context v) Env t A.
Lemma source_ren O s v R N p f:P.rename_parameters f (source O s v R N p)=source (rename_parameters f O)
 (E.move_setup f s) (E.move_frame f v) (rename_term f R) (rename_term f N) (fun i=>rename_term f (p i)).
Proof. unfold source;rewrite ArithmeticSupportedLiftActions.selected_rename,ArithmeticFusedZeroSelectionActions.old_ren,Z.helpers_ren,Z.data_ren;reflexivity. Qed.
Lemma target_ren s v f:P.rename_parameters f (target s v)=target (E.move_setup f s) (E.move_frame f v).
Proof. unfold target;rewrite ArithmeticTypingOffsetReamount.at_amount_rename,E.target_ren;reflexivity. Qed.
Lemma answer_ren O s v k C Env t A f:rename_formula f (answer O s v k C Env t A)=answer (rename_parameters f O)
 (E.move_setup f s) (E.move_frame f v) (rename_term f k) (rename_term f C) (rename_term f Env) (rename_term f t) (rename_term f A).
Proof. unfold answer;rewrite ArithmeticTypedReplacementSyntax.result_rename,E.interp_ren,Z.width_ren;reflexivity. Qed.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Section Captured.
Context (G:list formula) (O:parameters) (s:E.setup) (v:E.frame) (k C t A:term)
 (WM:derives G (Le (E.width s) (E.bound s)))
 (FUND:derives G (ArithmeticFusedFutureCompactChoice.funded (E.maps s) (E.worker s) (E.width s) (E.duration s)))
 (START:derives G (E.start s v))
 (OLD:derives G (Le (ArithmeticFusedZeroSelection.old O) (E.width s)))
 (HH:derives G (Le (Succ (Add (Succ (E.tick v)) (normal_bound O))) (E.duration s)))
 (HL:derives G (Le (normal_bound O) (E.remaining v)))
 (MO:derives G (conditions O)) (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C t A))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions (target s v))).
Let Q:=target s v.
Let J:=E.interpretation s.
Let CH:=and_left _ _ _ START.
Let IN:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ CH)).
Let MQ0:=and_left _ _ _ IN.
Let MJ:=and_left _ _ _ (and_right _ _ _ IN).
Let FR:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ START))).
Let PREFIX:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ FR))).
Let REPLAY:derives G (ArithmeticFusedFutureLiftedReplay.input (E.classifier s) (E.physical s) (K s)
 (E.bound s) (E.arity v) (E.domain v) (E.depth v) (E.env v)):=ltac:(field START).
Let ROOM:=and_left _ _ _ REPLAY.
Let BM:derives G (Le (normal_bound O) (E.bound s)):=ltac:(eapply Z.normal_visible;eassumption).
Let X:=Z.carrier s.
Local Ltac box_piece:=unfold box;ArithmeticFusedZeroSelection.pick.
Definition source_small:derives G (Le (ArithmeticFusedZeroSelection.old O) (P.src_bound (E.target s))).
Proof.
 eapply transitive;[exact OLD|].
 change (derives G (Le (E.width s) (V.input_at (E.origin s) (E.worker s) (E.width s) (E.bound s) (E.price s) (E.duration s)
 (B.data (E.worker s) (E.original_ctx s) (E.original_target s) (E.duration s))))).
 unfold V.input_at;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
 unfold V.input;ArithmeticFusedZeroSelection.pick.
Defined.
Definition target_scope:derives G (fact (P.scope_table Q) (Succ (P.scope_bound Q)) Context [E.depth v;E.context v]).
Proof.
 assert (AN:derives G (ArithmeticFusedFutureRebase.anchor (E.target s) (E.target_depth v) (E.original_target s)
 (E.passed v) (E.context v) (E.remaining v))).
 { eapply ArithmeticFusedFutureFrameAnchor.anchor;[exact CH|exact FR|field START|field START|field START]. }
 eapply ArithmeticBinderPrefixes.first;[apply symmetry;field PREFIX|].
 field (and_right _ _ _ (and_right _ _ _ AN)).
Defined.
Definition target_s:derives G (Le (ArithmeticFusedReentryCarrier.target X) (syntax_bound J)).
Proof. eapply transitive;[apply V.reentry_input|exact (ArithmeticTypingOffsetModels.source_target_bound G _ MQ0)]. Defined.
Definition target_n:derives G (Le (ArithmeticFusedReentryCarrier.target X) (normal_bound J)).
Proof. eapply transitive;[exact target_s|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity G _ MQ0)]. Defined.
Context (Rs Ns:term) (p:nat->term)
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions (source O s v Rs Ns p))).
Let SP:=source O s v Rs Ns p.
Definition source_capacity:derives G (ArithmeticSupportedPrefixCapacity.capacity SP (normal_bound O) (Z.helpers O s v) (Z.data O s v)).
Proof. apply ArithmeticSupportedPrefixCapacity.selected. Defined.
Definition target_capacity:derives G (ArithmeticSupportedPrefixCapacity.capacity Q (normal_bound O) (Z.helpers O s v) (Z.data O s v)).
Proof.
 eapply (ArithmeticSupportedPrefixCapacity.restrict G (E.target s) (E.duration s)
 (B.raw (E.origin s) (E.worker s) (E.original_ctx s) (E.original_target s) (E.duration s))
 (B.data (E.worker s) (E.original_ctx s) (E.original_target s) (E.duration s))
 (normal_bound O) (Z.helpers O s v) (Z.data O s v) (E.remaining v) (E.insertion v));
 [apply ArithmeticSupportedPrefixCapacity.selected|eapply Z.local_depth;exact HH|eapply Z.helpers_reserved;exact HH|eapply Z.data_reserved;exact HH|exact HL].
Defined.
Definition source_s:derives G (Le (P.out_bound SP) (syntax_bound J)).
Proof. change (derives G (Le (P.out_bound SP) (P.out_bound (E.target s)))).
 apply ArithmeticTypingOffsetLimitMonotonicity.selected_output;
 [exact source_small|eapply Z.local_depth;exact HH|eapply Z.helpers_reserved;exact HH|eapply Z.data_reserved;exact HH]. Defined.
Definition source_n:derives G (Le (P.out_aux_bound SP) (normal_bound J)).
Proof. change (derives G (Le (P.out_aux_bound SP) (P.out_aux_bound (E.target s)))).
 apply ArithmeticTypingOffsetLimitMonotonicity.selected_normal;
 [exact source_small|eapply Z.local_depth;exact HH|eapply Z.helpers_reserved;exact HH|eapply Z.data_reserved;exact HH]. Defined.
Definition source_wf:derives G (ArithmeticNormalizedFacts.fact (P.src_aux SP) (Succ (P.src_bound SP)) ArithmeticNormalizedProgram.Wf [k;C]).
Proof. eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [apply Z.normal_old|apply Z.syntax_old|exact (original_model _ _ MO)|exact (ArithmeticTypingOffsetSetup.source_original _ _ MP)|
 exact (normal_model _ _ MO)|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ MP)|].
 exact (ArithmeticTypingContext.typing_context G _ _ _ _ k C t A (normal_model _ _ MO) TY).
Defined.
Context (Rt Nt Wt It:term)
 (MT:derives G (ArithmeticTypedModelSyntax.point (ArithmeticFusedReentryCarrier.terminal X) Rt Nt Wt It)).
Let FF:=phase O s v k C Rs Ns p Rt Nt Wt It.
Let MN:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ MT.
Definition ready:ArithmeticFusedZeroFrameLeaves.ready G FF.
Proof.
 eapply (ArithmeticFusedZeroPrefixReady.ready G O J SP Q X (Z.base s) (Z.log s v) (normal_bound O)
 (Z.entry s) k C (E.depth v) (E.context v) (box O s v) Rt Nt Wt It).
 - exact MO.
 - exact MJ.
 - exact MN.
 - exact MP.
 - exact MQ.
 - exact source_capacity.
 - exact target_capacity.
 - exact source_s.
 - exact source_n.
 - reflexivity.
 - reflexivity.
 - eapply Z.syntax_carrier;eassumption.
 - eapply Z.normal_carrier;eassumption.
 - eapply Z.helpers_carrier;exact HH.
 - eapply Z.data_carrier;exact HH.
 - exact (Z.width_carrier G O s BM ROOM).
 - exact (Z.raw_origin G O s BM).
 - apply reflexive.
 - exact target_s.
 - exact target_n.
Defined.
Definition provider:ArithmeticFusedZeroFrameProvider.provider G FF.
Proof.
 eapply (ArithmeticFusedZeroFrameProvider.construct_covered G FF (ArithmeticFusedReentryCarrier.terminal X) Rt Nt Wt It);
 [reflexivity|reflexivity|reflexivity|exact ready| |exact source_capacity|exact target_capacity].
 intro r;destruct r;cbn [ArithmeticFusedZeroFrameProvider.needs_covered].
 - apply Z.log_floor.
 - eapply Z.source_base;eassumption.
 - eapply Z.source_entry;eassumption.
 - apply Z.syntax_old.
 - change (derives G (Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) (ArithmeticFusedZeroSelection.old O))).
   unfold ArithmeticFusedZeroSelection.old;ArithmeticFusedZeroSelection.pick.
 - change (derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) (ArithmeticFusedZeroSelection.old O))).
   unfold ArithmeticFusedZeroSelection.old;ArithmeticFusedZeroSelection.pick.
 - eapply transitive with (t:=Add X X).
   + apply ArithmeticAdditionOrder.monotone;[eapply Z.helpers_carrier;exact HH|eapply Z.data_carrier;exact HH].
   + unfold ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick.
 - exact source_wf.
 - exact target_scope.
 - eapply transitive with (t:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [X;X]).
   + unfold ArithmeticFusedZeroFrameAdvance.wflimit,ArithmeticNormalizedProgram.query;
     repeat first [solve [eapply Z.data_carrier;exact HH]|apply reflexive|apply pair_monotone].
   + eapply transitive;[|exact target_n];unfold ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick.
 - box_piece.
 - box_piece.
 - box_piece.
 - box_piece.
Defined.
Definition initialize_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v))):
 derives G (F.state FF (fields s v C Env) k C).
Proof.
 pose (Lo:=ArithmeticFusedAtomicAppendBudget.budget (E.bound s)).
 eapply (ArithmeticFusedZeroPrefixInitial.from_numerical G FF (K s) Lo Env
    (ArithmeticJointWorkerData.logarithm (E.clock v)) (Add C (E.context v)));
   [exact ready|reflexivity|reflexivity|field ROOM|eapply Z.numerical;eassumption|
    apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
    exact (Z.reserve G O s BM ROOM)| |exact (Z.allowance_worker G s ROOM)|
    exact source_wf|exact target_scope|exact WF|].
   - eapply ArithmeticFusedClosureBinderBudget.profile_index;[exact BQ| |field REPLAY|field HE].
     eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _
      (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] 0 TY)|exact BM].
   - eapply ArithmeticSupportedAtomicSource.environment;[field HE|field HE].
Defined.
(** Rank recovery uses this literal independently selected source/target
    family; it never identifies its prefix selectors with an initial layout. *)
Definition rank_frame_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v))):
 ArithmeticFusedLambdaRankRecovery.frame G FF (fields s v C Env) k C.
Proof. constructor.
 - exact ready.
 - exact provider.
 - box_piece.
 - eapply (ArithmeticFusedZeroPrefixInitial.bounded_fields G FF (fields s v C Env) k C (initialize_index S0 Env q BQ HE WF));
   [box_piece|box_piece|box_piece|].
   intros j lo hi;destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia;box_piece.
 - exact (initialize_index S0 Env q BQ HE WF).
Defined.
Definition lambda_rank_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v))) ann body r U V
 (EQ:derives G (Eq t (binary TLam ann body)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (F.terminal FF) Zero (E.depth v) Env A (binary TPi U V)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified J r (E.depth v) (E.context v) (binary TPi U V))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r).
Proof.
 assert (LT:derives G (ArithmeticTypedEnvironmentSyntax.typing O k C (binary TLam ann body) A)).
 { eapply ArithmeticFactTransport.transport;[|exact TY];repeat first [split|apply eq_reflexivity|exact EQ|exact tt]. }
 assert (LN:derives G (ArithmeticHereditaryNormalSyntax.normal O k (binary TLam ann body))).
 { unfold ArithmeticHereditaryNormalSyntax.normal in *;eapply ArithmeticFactTransport.transport;[|exact NF];repeat first [split|apply eq_reflexivity|exact EQ|exact tt]. }
 exact (ArithmeticFusedLambdaRankRecovery.recover_family G FF (fields s v C Env) k C ann body A r U V
 (rank_frame_index S0 Env q BQ HE WF) LT LN R CL).
Defined.
Definition lambda_rank_compact_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v))) ann body r U V
 (EQ:derives G (Eq t (binary TLam ann body)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t))
 (R:derives G (ArithmeticTypedEnvironmentSyntax.replaced (K s) Zero (E.depth v) Env A (binary TPi U V)))
 (CL:derives G (ArithmeticTypedEnvironmentSyntax.classified J r (E.depth v) (E.context v) (binary TPi U V))):
 derives G (ArithmeticWorkerBodyParallelResetGrade.exposed O k C ann body A r).
Proof.
 pose proof (initialize_index S0 Env q BQ HE WF) as ST.
 pose proof (ArithmeticFusedZeroFrameLeaves.terminal_cover G FF (fields s v C Env) k C ready ST) as CV.
 eapply (lambda_rank_index S0 Env q BQ HE WF ann body r U V EQ NF);[|exact CL].
 eapply (ArithmeticTypedDestinationCarriers.worker G (K s) (F.terminal FF) ArithmeticHereditaryProgram.Replace
 [Zero;E.depth v;Env;A;binary TPi U V]);
 [exact (Z.worker_conditions G s v START)|exact MN|eapply and_left;exact CV|
 eapply and_left;eapply and_right;exact CV|exact R].
Defined.
Definition run_normal_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (F.terminal FF) k t)):
 derives G (F.result FF k C t A (E.depth v) (E.context v) Env).
Proof.
 eapply (ArithmeticFusedZeroPrefixInitial.total_normal G FF ready provider (fields s v C Env) k C t A);
 [box_piece|box_piece|box_piece|exact (initialize_index S0 Env q BQ HE WF)| |exact TY|exact NF].
 intros j lo hi;destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia;box_piece.
Defined.
Definition compact_normal_index S0 Env q (BQ:derives G (Le q (E.bound s)))
 (HE:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K s) (E.bound s) q k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (F.terminal FF) k t)):
 derives G (answer O s v k C Env t A).
Proof.
 assert (NB:derives G (Le (normal_bound O) (Z.entry s))) by
 (eapply transitive;[apply Z.normal_old|eapply Z.source_entry;eassumption]).
 exact (ArithmeticFusedZeroCompactResult.recover G FF (fields s v C Env) k C t A ready
 (initialize_index S0 Env q BQ HE WF) TY NB (run_normal_index S0 Env q BQ HE WF NF)).
Defined.
Definition initialize S0 Env
 (HE:derives G (ArithmeticFusedClosureEnvironment.state O S0 Q (E.worker s) (E.bound s) k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v))):
 derives G (F.state FF (fields s v C Env) k C).
Proof.
 pose (Lo:=ArithmeticFusedAtomicAppendBudget.budget (E.bound s)).
 eapply (ArithmeticFusedZeroPrefixInitial.from_numerical G FF (K s) Lo Env
    (ArithmeticJointWorkerData.logarithm (E.clock v)) (Add C (E.context v)));
   [exact ready|reflexivity|reflexivity|field ROOM|eapply Z.numerical;eassumption|
    apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left|
    exact (Z.reserve G O s BM ROOM)| |exact (Z.allowance_worker G s ROOM)|
    exact source_wf|exact target_scope|exact WF|].
   - eapply ArithmeticFusedClosureBinderBudget.profile;[|field REPLAY|field HE].
     eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _
      (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;C;t;A] 0 TY)|exact BM].
   - eapply ArithmeticSupportedAtomicSource.environment;[field HE|field HE].
Defined.
Definition run_normal S0 Env
 (HE:derives G (ArithmeticFusedClosureEnvironment.state O S0 Q (E.worker s) (E.bound s) k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (F.terminal FF) k t)):
 derives G (F.result FF k C t A (E.depth v) (E.context v) Env).
Proof.
 eapply (ArithmeticFusedZeroPrefixInitial.total_normal G FF ready provider (fields s v C Env) k C t A);
 [box_piece|box_piece|box_piece|exact (initialize S0 Env HE WF)| |exact TY|exact NF].
 intros j lo hi;destruct j as [|[|[|[|[|[|[|[|j]]]]]]]];try lia;box_piece.
Defined.
Definition run S0 Env
 (HE:derives G (ArithmeticFusedClosureEnvironment.state O S0 Q (E.worker s) (E.bound s) k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)):
 derives G (F.result FF k C t A (E.depth v) (E.context v) Env).
Proof. apply (run_normal S0 Env HE WF);exact (ArithmeticFusedZeroPrefixReady.subject_normal G FF k t ready NF). Defined.
Definition compact_normal S0 Env
 (HE:derives G (ArithmeticFusedClosureEnvironment.state O S0 Q (E.worker s) (E.bound s) k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (F.terminal FF) k t)):
 derives G (answer O s v k C Env t A).
Proof.
 assert (NB:derives G (Le (normal_bound O) (Z.entry s))) by
 (eapply transitive;[apply Z.normal_old|eapply Z.source_entry;eassumption]).
 exact (ArithmeticFusedZeroCompactResult.recover G FF (fields s v C Env) k C t A ready
 (initialize S0 Env HE WF) TY NB (run_normal S0 Env HE WF NF)).
Defined.
Definition compact S0 Env
 (HE:derives G (ArithmeticFusedClosureEnvironment.state O S0 Q (E.worker s) (E.bound s) k C (E.depth v) (E.context v) Env))
 (WF:derives G (ArithmeticFusedWorkerRow.wf J (E.depth v) (E.context v)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal O k t)):
 derives G (answer O s v k C Env t A).
Proof. apply (compact_normal S0 Env HE WF);exact (ArithmeticFusedZeroPrefixReady.subject_normal G FF k t ready NF). Defined.
End Captured.
End ArithmeticFusedCapturedPrefix.
Print Assumptions ArithmeticFusedCapturedPrefix.provider.
Print Assumptions ArithmeticFusedCapturedPrefix.run.
Print Assumptions ArithmeticFusedCapturedPrefix.compact.
Print Assumptions ArithmeticFusedCapturedPrefix.compact_normal.
Print Assumptions ArithmeticFusedCapturedPrefix.compact_normal_index.

Print Assumptions ArithmeticFusedCapturedPrefix.lambda_rank_index.
Print Assumptions ArithmeticFusedCapturedPrefix.lambda_rank_compact_index.
