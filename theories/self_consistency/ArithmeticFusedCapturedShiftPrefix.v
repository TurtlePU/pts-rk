(** The actual physical binder pays the finite guards of captured-row
    transport from the prefix chosen before that binder was executed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticStructuralCallBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerConstructionSetup
 ArithmeticWorkerConstructionOperations ArithmeticHereditaryNaturalitySetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetContextData
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount ArithmeticFusedFutureTyping
 ArithmeticBinderPrefixes ArithmeticJointFrameSyntax ArithmeticJointWorkerData ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureFrameAnchor ArithmeticFusedFutureAnchor
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedFutureTypedBinder ArithmeticFusedFutureBinderReturn
 ArithmeticFusedFutureGuardedLeaves ArithmeticFusedFutureGuardedBinder ArithmeticFusedContextRecovery ArithmeticFusedCapturedNumerics
 ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosurePrefixFrame ArithmeticFusedClosurePrefixShift
 ArithmeticFusedClosureShift ArithmeticFusedClosureEnvironment ArithmeticFusedFutureEnvironmentStep ArithmeticOffsetIdentityBudget
 ArithmeticFusedFutureSourceReserve ArithmeticScopeCarrier ArithmeticDigitBounds.
Module ArithmeticFusedCapturedShiftPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation ext:=(ArithmeticCheckerProgram.binary GExtend).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let A:=constr:(and_right _ _ _ H) in field A].
Section Binder.
Context (G:list formula) (s:ArithmeticFusedFutureFrameEntries.setup) (v:ArithmeticFusedFutureFrameEntries.frame) (a:nat->term) (A Y e I:term)
 (START:derives G (ArithmeticFusedFutureFrameEntries.start s v))
 (MW:derives G (ArithmeticWorkerConstructionSetup.conditions (ArithmeticFusedFutureFrameEntries.worker s)))
 (CHILD:derives G (ArithmeticFusedFutureTypedBinder.joint s v A Y a))
 (MQ:derives G (ArithmeticTypingOffsetSetup.conditions
 (ArithmeticTypingOffsetReamount.at_amount (ArithmeticFusedFutureFrameEntries.target s) (ArithmeticFusedFutureFrameEntries.remaining v) (ArithmeticFusedFutureFrameEntries.insertion v)))).
Let W:=ArithmeticFusedFutureFrameEntries.worker s.
Let K:=ArithmeticWorkerConstructionSetup.source W.
Let Q:=ArithmeticTypingOffsetReamount.at_amount (ArithmeticFusedFutureFrameEntries.target s) (ArithmeticFusedFutureFrameEntries.remaining v) (ArithmeticFusedFutureFrameEntries.insertion v).
Let J:=ArithmeticFusedFutureFrameEntries.interpretation s.
Let m:=ArithmeticFusedFutureFrameEntries.bound s.
Let b:=ArithmeticFusedAtomicAppendBudget.budget m.
Let n:=ArithmeticFusedFutureFrameEntries.depth v.
Let D:=ArithmeticFusedFutureFrameEntries.context v.
Let H:=ArithmeticFusedFutureFrameEntries.duration s.
Let w:=ArithmeticFusedFutureFrameEntries.width s.
Let data:=ArithmeticFusedFutureBinderChoice.data W (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s) H.
Let c:=ArithmeticFusedFutureObserverChoice.context_head w H data.
Let sp:=ArithmeticFusedFutureObserverChoice.scope_head w H data.
Let choice:=and_left _ _ _ START.
Let FR:derives G (ArithmeticJointFrameSyntax.frame (ArithmeticFusedFutureFrameEntries.source s) (ArithmeticFusedFutureFrameEntries.target s) (ArithmeticFusedFutureFrameEntries.physical s)
 (ArithmeticFusedFutureBinderChoice.base (ArithmeticFusedFutureFrameEntries.origin s) W) (ArithmeticFusedFutureBinderChoice.logarithm W (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s)) H (ArithmeticFusedFutureFrameEntries.tick v) (ArithmeticFusedFutureFrameEntries.clock v) (ArithmeticFusedFutureFrameEntries.cost v)
 (ArithmeticFusedFutureFrameEntries.source_depth v) (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.target_depth v) (ArithmeticFusedFutureFrameEntries.original_target s) (ArithmeticFusedFutureFrameEntries.passed v) (ArithmeticFusedFutureFrameEntries.arity v) (ArithmeticFusedFutureFrameEntries.domain v) n D):=ltac:(field START).
Let RP:derives G (ArithmeticFusedFutureLiftedReplay.input (ArithmeticFusedFutureFrameEntries.classifier s) (ArithmeticFusedFutureFrameEntries.physical s) K m (ArithmeticFusedFutureFrameEntries.arity v) (ArithmeticFusedFutureFrameEntries.domain v) n (ArithmeticFusedFutureFrameEntries.env v)):=ltac:(field START).
Let ROOM:=and_left _ _ _ RP.
Let BP:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ CHILD))).
Definition data_source:derives G (Le data (ArithmeticTypingOffsetParameters.src_bound Q)).
Proof.
 eapply transitive;[exact (ArithmeticCallBounds.call_field G ArithmeticCheckerProgram.Context [Add w H;data] 1)|].
 eapply transitive;[apply ArithmeticFusedContextRecovery.data_cover;unfold ArithmeticFusedFutureAnchor.floor;apply ArithmeticAdditionCancellation.extend_right|].
 exact (ArithmeticFusedFutureObserverChoice.context_input G (ArithmeticFusedFutureFrameEntries.origin s) W w m (ArithmeticFusedFutureFrameEntries.price s) H data).
Defined.
Definition current_worker_data:derives G (Le (worker_bound (ArithmeticFusedFutureFrameEntries.physical s)) data).
Proof. exact (ArithmeticFusedFutureFrameAnchor.worker_bound G (ArithmeticFusedFutureFrameEntries.origin s) W (ArithmeticFusedFutureFrameEntries.tables s) (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s)
 w m (ArithmeticFusedFutureFrameEntries.price s) H (ArithmeticFusedFutureFrameEntries.physical s) (ArithmeticFusedFutureFrameEntries.tick v) (ArithmeticFusedFutureFrameEntries.clock v) (ArithmeticFusedFutureFrameEntries.cost v) (ArithmeticFusedFutureFrameEntries.source_depth v) (ArithmeticFusedFutureFrameEntries.target_depth v)
 (ArithmeticFusedFutureFrameEntries.passed v) (ArithmeticFusedFutureFrameEntries.arity v) (ArithmeticFusedFutureFrameEntries.domain v) n D FR). Defined.
Definition allowance_data:derives G (Le b data).
Proof. eapply transitive;[exact (ArithmeticFusedCapturedNumerics.allowance_worker G s ROOM)|].
 eapply transitive;[field ROOM|exact current_worker_data]. Defined.
Definition allowance_source:derives G (Le b (ArithmeticTypingOffsetParameters.src_bound Q)).
Proof. exact (transitive G _ _ _ allowance_data data_source). Defined.
Definition child_data:derives G (Le (ext D Y) data).
Proof.
 eapply transitive;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact CHILD|].
 eapply ArithmeticFusedFutureFrameAnchor.data_bound;exact CHILD.
Defined.
Definition child_depth:derives G (Le (Add n (Succ Zero)) (Add w H)).
Proof.
 assert (EQ:derives G (Eq (Add n (Succ Zero)) (Add (ArithmeticFusedFutureFrameEntries.target_depth v) (Succ (ArithmeticFusedFutureFrameEntries.passed v))))).
 { eapply ArithmeticEquality.transitivity;[|eapply and_left;eapply and_right;exact BP].
   eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. }
 eapply left_equality;[apply symmetry;exact EQ|].
 eapply ArithmeticFusedFutureFrameAnchor.depth_bound;[exact CHILD|field START].
Defined.
Definition context_head:derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Context [Add n (Succ Zero);ext D Y]) c).
Proof. unfold c,ArithmeticFusedFutureObserverChoice.context_head,ArithmeticCheckerProgram.invoke;
 repeat first [exact child_depth|exact child_data|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition scope_head:derives G (Le (ArithmeticCheckerProgram.invoke ArithmeticCheckerProgram.Scope [Add n (Succ Zero);b]) sp).
Proof. unfold sp,ArithmeticFusedFutureObserverChoice.scope_head,ArithmeticCheckerProgram.invoke;
 repeat first [exact child_depth|exact allowance_data|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Defined.
Definition child_seed:derives G (Le (ext D Y) (ArithmeticOffsetContextData.seed (ArithmeticTypingOffsetParameters.contexts Q))).
Proof. eapply transitive;[exact child_data|eapply transitive;[exact data_source|]].
 eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound G Q MQ)|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition raw_cover:derives G (Le (syntax_bound K) (ArithmeticOffsetSubstitutionSetup.raw_source_bound (ArithmeticTypingOffsetParameters.substitutions Q))).
Proof. eapply transitive;[exact (ArithmeticWorkerConstructionSetup.source_syntax_include G W MW)|].
 eapply transitive;[exact (ArithmeticWorkerConstructionOperations.completion_include G W MW)|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ choice)))]. Defined.
Definition interpretation:derives G (ArithmeticFusedFutureTyping.interpretation Q J).
Proof. pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ choice))) as OLDI.
 unfold ArithmeticFusedFutureTyping.interpretation;repeat first [exact MQ|field OLDI|apply and_intro]. Defined.
Definition current_scope:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.scope_table Q)
 (Succ (ArithmeticTypingOffsetParameters.scope_bound Q)) ArithmeticCheckerProgram.Context [n;D]).
Proof. exact (ArithmeticFusedFutureGuardedLeaves.context_scope G s v START). Defined.
Definition current_wf:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ FR)))) as OLD.
 eapply (ArithmeticBinderPrefixes.first G (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf)
 (Add (ArithmeticFusedFutureFrameEntries.target_depth v) (ArithmeticFusedFutureFrameEntries.passed v)) n [D]);
 [apply symmetry;eapply and_left;eapply and_right;exact OLD|field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ OLD)))].
Defined.
Definition construct g gv
 (TA:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [n;D;Y;ArithmeticCheckerProgram.unary TSort g]))
 (NA:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;Y]))
 (NV:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_original Q)
 (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) ArithmeticCheckerProgram.Natural [g;gv]))
 (NY:derives G (ArithmeticHereditaryNormalSyntax.normal K n Y))
 (HR:derives G (Le (Add (Succ Zero) e) (ArithmeticFusedFutureFrameEntries.remaining v)))
 (NB:derives G (Le (Succ n) m))
 (NEXT:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount Q e I))):
 derives G (ArithmeticFusedClosurePrefixShift.frame Q J b n D Y e c sp I).
Proof.
 assert (MC:derives G (Le (ArithmeticWorkerConstructionSetup.scope_bound W) (ArithmeticTypingOffsetParameters.context_bound Q))).
 { eapply transitive;[exact (ArithmeticFusedFutureBinderChoice.data_room G W
   (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s) H)|].
   eapply transitive;[exact data_source|exact (ArithmeticTypingOffsetModels.source_context_bound G Q MQ)]. }
 eapply (ArithmeticFusedClosurePrefixFrame.construct G Q J b n D Y g gv e c sp I
 (ArithmeticWorkerConstructionSetup.scope_bound W) (ArithmeticWorkerConstructionSetup.scope_table W));
 [exact interpretation|exact current_scope|exact current_wf|exact (ArithmeticWorkerConstructionSetup.scope_model G W MW)|exact MC|
 exact (ArithmeticWorkerConstructionOperations.source_normal_scope G W n Y MW NY)|exact TA|exact NA|exact NV|exact child_seed|exact HR|
 exact context_head| | |exact scope_head|exact allowance_source|exact (transitive G (Succ n) m b NB (ArithmeticFusedAtomicAppendBudget.original G m))|exact NEXT].
 - exact (ArithmeticFusedFutureFrameAnchor.context_floor G (ArithmeticFusedFutureFrameEntries.origin s) W
   (ArithmeticFusedFutureFrameEntries.tables s) (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s)
   w m (ArithmeticFusedFutureFrameEntries.price s) H choice).
 - exact (ArithmeticFusedFutureFrameAnchor.scope_floor G (ArithmeticFusedFutureFrameEntries.origin s) W
   (ArithmeticFusedFutureFrameEntries.tables s) (ArithmeticFusedFutureFrameEntries.original_ctx s) (ArithmeticFusedFutureFrameEntries.original_target s)
   w m (ArithmeticFusedFutureFrameEntries.price s) H choice).
Defined.
Definition capture O S0 q k C Env g gv
 (FX:derives G (ArithmeticFusedFutureEnvironmentStep.fixed W (ArithmeticFusedFutureFrameEntries.maps s) J m))
 (MO:derives G (conditions O)) (PA:derives G (Le (ArithmeticOffsetIdentityBudget.reserve O) m))
 (CX:derives G (ArithmeticCheckerFacts.fact (syntax_table O) (Succ (syntax_bound O)) ArithmeticCheckerProgram.Context [k;C]))
 (HE:derives G (ArithmeticFusedClosureEnvironment.enveloped O S0 Q K m q k C n D Env))
 (BQ:derives G (Le (Succ q) m))
 (TA:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [n;D;Y;ArithmeticCheckerProgram.unary TSort g]))
 (NA:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_aux Q)
 (Succ (ArithmeticTypingOffsetParameters.out_aux_bound Q)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;Y]))
 (NV:derives G (ArithmeticCheckerFacts.fact (ArithmeticTypingOffsetParameters.out_original Q)
 (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) ArithmeticCheckerProgram.Natural [g;gv]))
 (NY:derives G (ArithmeticHereditaryNormalSyntax.normal K n Y))
 (HR:derives G (Le (Add (Succ Zero) e) (ArithmeticFusedFutureFrameEntries.remaining v)))
 (NB:derives G (Le (Succ n) m))
 (NEXT:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount Q e I))):
 derives G (ArithmeticFusedClosureShift.chosen O W S0 Q m q k C n D Y Env e I).
Proof.
 assert (BO:derives G (Le (syntax_bound O) m)) by
 (eapply transitive;[apply ArithmeticOffsetIdentityBudget.syntax_price|exact PA]).
 assert (SF:derives G (Le (ArithmeticScopeCarrier.scope_limit (syntax_bound O)) (syntax_bound K))).
 { eapply transitive with (t:=ArithmeticScopeCarrier.scope_limit (ArithmeticFusedFutureSourceReserve.visible O));
   [apply ArithmeticScopeCarrier.field_limit;apply ArithmeticDigitBounds.extend_left|].
   eapply transitive;[apply ArithmeticFusedFutureSourceReserve.scope|].
   eapply transitive;[apply ArithmeticOffsetIdentityBudget.seed_price|].
   eapply transitive;[exact PA|eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_price|field ROOM]]. }
 eapply (ArithmeticFusedClosureShift.construct G O W (ArithmeticFusedFutureFrameEntries.maps s) J S0 Q J m q k C n D Y Env e c sp I);
 [reflexivity|reflexivity|].
 unfold ArithmeticFusedClosureShift.seed;do 8 (apply and_intro;[assumption|]);apply and_intro;
 [exact (construct g gv TA NA NV NY HR NB NEXT)|exact raw_cover].
Defined.
End Binder.
End ArithmeticFusedCapturedShiftPrefix.
Print Assumptions ArithmeticFusedCapturedShiftPrefix.child_depth.
Print Assumptions ArithmeticFusedCapturedShiftPrefix.child_seed.
Print Assumptions ArithmeticFusedCapturedShiftPrefix.raw_cover.
Print Assumptions ArithmeticFusedCapturedShiftPrefix.construct.
Print Assumptions ArithmeticFusedCapturedShiftPrefix.capture.
