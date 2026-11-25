(** Build the zero-rank typing frame at independent source/target prefixes.
    The terminal model is paid by the preselected re-entry carrier; the
    classifier observer is the actual destination observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTreeCodes
 ArithmeticNormalCallBounds ArithmeticScopeCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticSupportedPrefixCapacity
 ArithmeticSupportedEnvironmentFrame ArithmeticSupportedLiftNumerics ArithmeticParallelPassBudget
 ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation ArithmeticGuardedPriceActions
 ArithmeticJointWorkerReserve ArithmeticJointWorkerStorage ArithmeticFusedTerminalEnvironment
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroBinderRoom ArithmeticFusedZeroApplicationRoom
 ArithmeticFusedZeroApplicationClosure ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameAdvance ArithmeticRawNormalRecoverySyntax ArithmeticFusedReentryCarrier
 ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingNormality.
Module ArithmeticFusedZeroPrefixReady.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds
 ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Local Abbreviation carrier:=ArithmeticFusedReentryCarrier.target.
Local Abbreviation terminal_size:=ArithmeticFusedReentryCarrier.terminal.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition scalar G (f:term->term) x y
 (sub:forall t sigma,subst_term sigma (f t)=f (subst_term sigma t))
 (H:derives G (Le x y)):derives G (Le (f x) (f y)).
Proof. pose proof (ArithmeticParallelPassBudget.expression_monotone (f (Var 0))
 G (fun _=>x) (fun _=>y) (fun _=>H)) as P;rewrite !sub in P;exact P. Defined.
Definition binary G (f:term->term->term) x y u v
 (sub:forall a b sigma,subst_term sigma (f a b)=f (subst_term sigma a) (subst_term sigma b))
 (H:derives G (Le x y)) (K:derives G (Le u v)):derives G (Le (f x u) (f y v)).
Proof.
 pose (a:=fun i=>match i with 0=>x|_=>u end).
 pose (b:=fun i=>match i with 0=>y|_=>v end).
 assert (AB:forall i,derives G (Le (a i) (b i))) by (intros [|i];assumption).
 pose proof (ArithmeticParallelPassBudget.expression_monotone (f (Var 0) (Var 1)) G a b AB) as P.
 rewrite !sub in P;exact P.
Defined.
Definition family O J P Q X B b h M k C n D cap R V U I:=Family O J
 (ArithmeticTypedModelSyntax.instance (terminal_size X) R V U I) J P Q B b h M k C n D cap.
Section Ready.
Context (G:list formula) (O J:parameters) (P Q:ArithmeticTypingOffsetParameters.parameters)
 (X B b h M k C n D cap R V U I:term).
Let F:=family O J P Q X B b h M k C n D cap R V U I.
Let N:=terminal F.
Context (MO:derives G (conditions O)) (MJ:derives G (conditions J))
 (MN:derives G (conditions N))
 (MP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (CP:derives G (ArithmeticSupportedPrefixCapacity.capacity P h (helpers F) (data F)))
 (CQ:derives G (ArithmeticSupportedPrefixCapacity.capacity Q h (helpers F) (data F)))
 (PS:derives G (Le (ArithmeticTypingOffsetParameters.out_bound P) (syntax_bound J)))
 (PN:derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound P) (normal_bound J)))
 (JS:syntax_bound J=ArithmeticTypingOffsetParameters.out_bound Q)
 (JN:normal_bound J=ArithmeticTypingOffsetParameters.out_aux_bound Q)
 (OS:derives G (Le (syntax_bound O) X)) (ON:derives G (Le (normal_bound O) X))
 (VH:derives G (Le (helpers F) X)) (VD:derives G (Le (data F) X))
 (VW:derives G (Le (width F) X))
 (OW:derives G (Le (normal_bound O) (raw F)))
 (PH:derives G (Le (normal_bound O) h))
 (CS:derives G (Le (carrier X) (syntax_bound J)))
 (CN:derives G (Le (carrier X) (normal_bound J))).
Let TS:derives G (Le (terminal_size X) (syntax_bound N)):=ArithmeticTypedModelSyntax.syntax_cover _ _.
Let TN:derives G (Le (terminal_size X) (normal_bound N)):=ArithmeticTypedModelSyntax.normal_cover _ _.
Local Ltac term_piece H:=eapply transitive;[|exact H];unfold terminal_size,ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick.
Local Ltac target_piece H:=eapply transitive;[|exact H];unfold carrier,ArithmeticFusedReentryCarrier.target;ArithmeticFusedZeroSelection.pick.
Definition x_terminal:derives G (Le X (terminal_size X)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|];unfold terminal_size,ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick. Defined.
Definition seed:derives G (Le (ArithmeticFusedTerminalEnvironment.seed B b h) (terminal_size X)).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact VH|exact VD]|].
 unfold terminal_size,ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick. Defined.
Local Definition target_aux:derives G (Le (carrier X) (ArithmeticTypingOffsetParameters.out_aux_bound Q)).
Proof. rewrite <-JN;exact CN. Defined.
Local Ltac at_terminal H T:=eapply transitive;[exact H|eapply transitive;[exact x_terminal|exact T]].
Definition ready:ArithmeticFusedZeroFrameLeaves.ready G F.
Proof.
 intro r;destruct r;cbn [guard].
 - exact MO.
 - exact MJ.
 - exact MN.
 - exact MJ.
 - exact MP.
 - exact MQ.
 - at_terminal OS TS.
 - at_terminal ON TN.
 - target_piece CS.
 - target_piece CN.
 - exact PS.
 - exact PN.
 - change (derives G (Le (ArithmeticTypingOffsetParameters.out_bound Q) (syntax_bound J)));rewrite JS;apply reflexive.
 - change (derives G (Le (ArithmeticTypingOffsetParameters.out_aux_bound Q) (normal_bound J)));rewrite JN;apply reflexive.
 - eapply and_left;exact CP.
 - eapply and_left;exact CQ.
 - exact (ArithmeticSupportedPrefixCapacity.data_seed G P h (helpers F) (data F) CP).
 - exact (ArithmeticSupportedPrefixCapacity.data_seed G Q h (helpers F) (data F) CQ).
 - eapply transitive with (t:=ArithmeticSupportedEnvironmentFrame.typing_limit X X X);[|target_piece target_aux].
   unfold ArithmeticSupportedEnvironmentFrame.typing_limit,ArithmeticNormalizedProgram.query;
   repeat first [exact VD|apply reflexive|apply pair_monotone].
 - at_terminal VH TS.
 - eapply transitive;[exact VD|exact x_terminal].
 - at_terminal VH TN.
 - eapply transitive;[exact VH|eapply transitive;[exact x_terminal|apply ArithmeticTypedModelSyntax.entry_cover]].
 - exact OW.
 - eapply transitive with (t:=ArithmeticScopeCarrier.scope_limit (Add X X));[|term_piece TS].
   eapply scalar;[exact ArithmeticScopeCarrier.scope_limit_subst|apply ArithmeticAdditionOrder.monotone;[exact ON|exact OS]].
 - eapply transitive with (t:=ArithmeticNormalCallBounds.both_head (Add X X) (Add X X));[|term_piece TN].
   eapply binary;[exact ArithmeticNormalCallBounds.both_subst|apply ArithmeticAdditionOrder.monotone;[exact ON|exact OS]|
    apply ArithmeticAdditionOrder.monotone;[exact ON|exact OS]].
 - at_terminal VW TS.
 - eapply transitive;[exact VW|exact x_terminal].
 - eapply transitive with (t:=ArithmeticFusedZeroBinderRoom.worker X);[|unfold N,F,family;cbn [terminal worker_bound];unfold terminal_size,ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick].
   eapply scalar;[exact ArithmeticGuardedPriceActions.fused_zero_variable_worker_subst|exact VW].
 - eapply transitive with (t:=ArithmeticFusedZeroBinderRoom.normal X X);[|target_piece CN].
   eapply binary;[exact ArithmeticGuardedPriceActions.fused_zero_frame_leaves_binder_normal_subst|exact VW|exact VD].
 - eapply transitive with (t:=ArithmeticFusedZeroApplicationRoom.worker X);[|unfold N,F,family;cbn [terminal worker_bound];unfold terminal_size,ArithmeticFusedReentryCarrier.terminal;ArithmeticFusedZeroSelection.pick].
   eapply scalar;[exact ArithmeticGuardedPriceActions.fused_zero_frame_leaves_app_worker_subst|exact VW].
 - eapply transitive with (t:=ArithmeticFusedZeroApplicationRoom.normal (Add X X));[|target_piece CN].
   eapply scalar;[exact ArithmeticGuardedPriceActions.fused_zero_frame_leaves_app_normal_subst|
    apply ArithmeticAdditionOrder.monotone;[exact VW|exact VD]].
 - target_piece CS.
 - target_piece CN.
 - eapply transitive with (t:=ArithmeticPolynomialWorkerScope.capacity X);[|target_piece CS].
   eapply scalar;[exact ArithmeticPolynomialWorkerScope.capacity_subst|exact VW].
 - eapply transitive with (t:=ArithmeticFusedDomainQuotation.capacity X);[|target_piece CN].
   eapply scalar;[exact ArithmeticGuardedPriceActions.fused_domain_quotation_capacity_subst|exact VW].
 - apply reflexive.
 - apply reflexive.
 - exact PH.
Defined.
Definition provider
 (JT:normal_table J=ArithmeticTypingOffsetParameters.out_aux Q)
 (H5:derives G (Le (ArithmeticTreeCodes.numeral 5) b))
 (SB:derives G (Le (ArithmeticTypingOffsetParameters.src_bound P) B))
 (SE:derives G (Le (ArithmeticTypingOffsetParameters.src_bound P) M))
 (SO:derives G (Le (syntax_bound O) (ArithmeticTypingOffsetParameters.src_bound P)))
 (SC:derives G (Le (ArithmeticScopeCarrier.scope_limit (normal_bound O)) (ArithmeticTypingOffsetParameters.src_bound P)))
 (SN:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit (ArithmeticScopeCarrier.scope_limit (normal_bound O))) (ArithmeticTypingOffsetParameters.src_bound P)))
 (SW:derives G (ArithmeticNormalizedFacts.fact (ArithmeticTypingOffsetParameters.src_aux P)
  (Succ (ArithmeticTypingOffsetParameters.src_bound P)) ArithmeticNormalizedProgram.Wf [k;C]))
 (TW:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
  (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [n;D]))
 (BH:derives G (Le (helpers F) cap)) (BD:derives G (Le (data F) cap))
 (BT:derives G (Le h cap)) (BB:derives G (Le (ArithmeticJointWorkerStorage.reserved B b h) cap)):
 ArithmeticFusedZeroFrameProvider.provider G F.
Proof.
 eapply (ArithmeticFusedZeroFrameProvider.construct_covered G F (terminal_size X) R V U I);
 [reflexivity|exact JN|exact JT|exact ready| |exact CP|exact CQ].
 intro r;destruct r;cbn [ArithmeticFusedZeroFrameProvider.needs_covered].
 - exact H5.
 - exact SB.
 - exact SE.
 - exact SO.
 - exact SC.
 - exact SN.
 - exact seed.
 - exact SW.
 - exact TW.
 - eapply transitive with (t:=ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [X;X]);[|target_piece CN].
   unfold ArithmeticFusedZeroFrameAdvance.wflimit,ArithmeticNormalizedProgram.query;
   repeat first [exact VD|apply reflexive|apply pair_monotone].
 - exact BH.
 - exact BD.
 - exact BT.
 - exact BB.
Defined.
End Ready.
Definition subject_normal G F k t (M:ArithmeticFusedZeroFrameLeaves.ready G F)
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal (origin F) k t)):
 derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k t).
Proof.
 eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound (origin F)) (normal_bound (terminal F))
 (syntax_bound (origin F)) (syntax_bound (terminal F)) (syntax_table (origin F)) (syntax_table (terminal F))
 (normal_table (origin F)) (normal_table (terminal F)) ArithmeticNormalizedProgram.Normal [k;t]);
 [exact (M source_normal)|exact (M source_syntax)|exact (original_model _ _ (M origin_model))|
 exact (original_model _ _ (M terminal_model))|exact (normal_model _ _ (M origin_model))|
 exact (normal_model _ _ (M terminal_model))|exact NF].
Defined.
Definition classifier_normal G F k C witness t (M:ArithmeticFusedZeroFrameLeaves.ready G F)
 (TY:derives G (ArithmeticTypedEnvironmentSyntax.typing (origin F) k C witness t)):
 derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k t).
Proof.
 exact (ArithmeticTypingNormality.type_normal G _ _ _ _ _ _ _ _ k C witness t
 (M old_scope) (M old_normal) (original_model _ _ (M origin_model)) (original_model _ _ (M terminal_model))
 (normal_model _ _ (M origin_model)) (normal_model _ _ (M terminal_model)) TY).
Defined.
End ArithmeticFusedZeroPrefixReady.
Print Assumptions ArithmeticFusedZeroPrefixReady.ready.
Print Assumptions ArithmeticFusedZeroPrefixReady.provider.
Print Assumptions ArithmeticFusedZeroPrefixReady.classifier_normal.
