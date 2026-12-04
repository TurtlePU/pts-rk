(** Rank-zero typing leaves at any supported frame inside the fixed finite
    carrier. Setup consists of fixed model conditions and numeric inclusions,
    independent of the clause, local worker, replacement or its outputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticSupportedEnvironmentFrame
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFixedOriginInterpretation ArithmeticFusedZeroVariable
 ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameActions ArithmeticSupportedLiftActions
 ArithmeticFusedZeroApplicationRoom ArithmeticFusedZeroBinderRoom ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroBinderClosure ArithmeticFusedZeroApplicationClosure
 ArithmeticHereditaryProgram ArithmeticJointApplicationBounds ArithmeticJointStructuralCases ArithmeticJointApplicationAssembly ArithmeticFusedTerminalEnvironment ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalOperations
 ArithmeticCountedModelSyntax ArithmeticPolynomialWorkerScope ArithmeticFusedDomainQuotation.
Module ArithmeticFusedZeroFrameLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds.
Inductive requirement:=
 | origin_model | class_model | terminal_model | destination_model | source_offsets | target_offsets | source_syntax | source_normal | terminal_syntax | terminal_normal | offset_source_syntax | offset_source_normal | offset_target_syntax | offset_target_normal | offset_source_depth | offset_target_depth | offset_source_seed | offset_target_seed | offset_typing_capacity | frame_syntax | frame_worker | frame_normal | frame_entry | source_width | old_scope | old_normal | output_syntax | output_worker | binder_worker | binder_typing | app_worker | app_typing | comparison_syntax | comparison_normal | quote_syntax | quote_normal | class_syntax | class_normal | phase_depth.
Definition guard F r:=match r with
 | origin_model=>conditions (origin F)
 | class_model=>conditions (classes F)
 | terminal_model=>conditions (terminal F)
 | destination_model=>conditions (destination F)
 | source_offsets=>ArithmeticTypingOffsetSetup.conditions (source_prefix F)
 | target_offsets=>ArithmeticTypingOffsetSetup.conditions (target_prefix F)
 | source_syntax=>Le (syntax_bound (origin F)) (syntax_bound (terminal F))
 | source_normal=>Le (normal_bound (origin F)) (normal_bound (terminal F))
 | terminal_syntax=>Le (syntax_bound (terminal F)) (syntax_bound (destination F))
 | terminal_normal=>Le (normal_bound (terminal F)) (normal_bound (destination F))
 | offset_source_syntax=>Le (ArithmeticTypingOffsetParameters.out_bound (source_prefix F)) (syntax_bound (classes F))
 | offset_source_normal=>Le (ArithmeticTypingOffsetParameters.out_aux_bound (source_prefix F)) (normal_bound (classes F))
 | offset_target_syntax=>Le (ArithmeticTypingOffsetParameters.out_bound (target_prefix F)) (syntax_bound (destination F))
 | offset_target_normal=>Le (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F)) (normal_bound (destination F))
 | offset_source_depth=>Le (depth F) (ArithmeticTypingOffsetParameters.amount (source_prefix F))
 | offset_target_depth=>Le (depth F) (ArithmeticTypingOffsetParameters.amount (target_prefix F))
 | offset_source_seed=>Le (data F) (ArithmeticFixedOriginInterpretation.seed (source_prefix F))
 | offset_target_seed=>Le (data F) (ArithmeticFixedOriginInterpretation.seed (target_prefix F))
 | offset_typing_capacity=>Le (ArithmeticSupportedEnvironmentFrame.typing_limit (data F) (data F) (data F)) (ArithmeticTypingOffsetParameters.out_aux_bound (target_prefix F))
 | frame_syntax=>Le (helpers F) (syntax_bound (terminal F))
 | frame_worker=>Le (data F) (worker_bound (terminal F))
 | frame_normal=>Le (helpers F) (normal_bound (terminal F))
 | frame_entry=>Le (helpers F) (entry_bound (terminal F))
 | source_width=>Le (normal_bound (origin F)) (raw F)
 | old_scope=>Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound (origin F)) (syntax_bound (origin F)))) (syntax_bound (terminal F))
 | old_normal=>Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound (origin F)) (syntax_bound (origin F))) (Add (normal_bound (origin F)) (syntax_bound (origin F)))) (normal_bound (terminal F))
 | output_syntax=>Le (width F) (syntax_bound (terminal F))
 | output_worker=>Le (width F) (worker_bound (terminal F))
 | binder_worker=>Le (ArithmeticFusedZeroBinderRoom.worker (width F)) (worker_bound (terminal F))
 | binder_typing=>Le (ArithmeticFusedZeroBinderRoom.normal (width F) (data F)) (normal_bound (destination F))
 | app_worker=>Le (ArithmeticFusedZeroApplicationRoom.worker (width F)) (worker_bound (terminal F))
 | app_typing=>Le (ArithmeticFusedZeroApplicationRoom.normal (Add (width F) (data F))) (normal_bound (destination F))
 | comparison_syntax=>Le (ArithmeticFusedZeroApplicationClosure.capacity (terminal F)) (syntax_bound (destination F))
 | comparison_normal=>Le (ArithmeticFusedZeroApplicationClosure.capacity (terminal F)) (normal_bound (destination F))
 | quote_syntax=>Le (ArithmeticPolynomialWorkerScope.capacity (width F)) (syntax_bound (destination F))
 | quote_normal=>Le (ArithmeticFusedDomainQuotation.capacity (width F)) (normal_bound (destination F))
 | class_syntax=>Le (syntax_bound (classes F)) (syntax_bound (destination F))
 | class_normal=>Le (normal_bound (classes F)) (normal_bound (destination F))
 | phase_depth=>Le (normal_bound (origin F)) (depth F)
end.

Lemma binder_normal_rename H C f:rename_term f (ArithmeticFusedZeroBinderRoom.normal H C)=
 ArithmeticFusedZeroBinderRoom.normal (rename_term f H) (rename_term f C).
Proof. unfold ArithmeticFusedZeroBinderRoom.normal,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;
 cbn [map];rewrite ArithmeticFusedZeroVariable.large_rename;reflexivity. Qed.
Lemma app_worker_rename H f:rename_term f (ArithmeticFusedZeroApplicationRoom.worker H)=ArithmeticFusedZeroApplicationRoom.worker (rename_term f H).
Proof. unfold ArithmeticFusedZeroApplicationRoom.worker,ArithmeticFusedZeroApplicationRoom.replacement,ArithmeticHereditaryProgram.query;cbn [rename_term];
 rewrite ArithmeticCallSyntax.invoke_rename,ArithmeticJointApplicationBounds.limit_rename;cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma app_normal_rename H f:rename_term f (ArithmeticFusedZeroApplicationRoom.normal H)=ArithmeticFusedZeroApplicationRoom.normal (rename_term f H).
Proof. unfold ArithmeticFusedZeroApplicationRoom.normal,ArithmeticNormalizedProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map];
 rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma data_rename F f:rename_term f (data F)=data (rename_family f F).
Proof. unfold data;rewrite ArithmeticSupportedLiftActions.data_limit_rename;reflexivity. Qed.
Lemma helpers_rename F f:rename_term f (helpers F)=helpers (rename_family f F).
Proof. unfold helpers;rewrite ArithmeticSupportedLiftActions.helper_limit_rename;reflexivity. Qed.
Lemma guard_rename F r f:rename_formula f (guard F r)=guard (rename_family f F) r.
Proof. destruct r;cbn [guard rename_formula].
 - rewrite conditions_rename;reflexivity.
 - rewrite conditions_rename;reflexivity.
 - rewrite conditions_rename;reflexivity.
 - rewrite conditions_rename;reflexivity.
 - rewrite ArithmeticTypingOffsetSetup.conditions_rename;reflexivity.
 - rewrite ArithmeticTypingOffsetSetup.conditions_rename;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - rewrite data_rename,ArithmeticFixedOriginInterpretation.seed_rename;reflexivity.
 - rewrite data_rename,ArithmeticFixedOriginInterpretation.seed_rename;reflexivity.
 - rewrite ArithmeticSupportedEnvironmentFrame.typing_limit_rename,data_rename;reflexivity.
 - rewrite helpers_rename;reflexivity.
 - rewrite data_rename;reflexivity.
 - rewrite helpers_rename;reflexivity.
 - rewrite helpers_rename;reflexivity.
 - rewrite ArithmeticFusedZeroFrameActions.raw_ren;reflexivity.
 - rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity.
 - rewrite ArithmeticFusedZeroApplicationClosure.both_rename;reflexivity.
 - rewrite ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - rewrite ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - rewrite ArithmeticFusedZeroVariable.worker_rename,ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - rewrite binder_normal_rename,ArithmeticFusedZeroFrameActions.width_ren,data_rename;reflexivity.
 - rewrite app_worker_rename,ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - rewrite app_normal_rename;cbn [rename_term];rewrite ArithmeticFusedZeroFrameActions.width_ren,data_rename;reflexivity.
 - rewrite ArithmeticFusedZeroApplicationClosure.capacity_rename;reflexivity.
 - rewrite ArithmeticFusedZeroApplicationClosure.capacity_rename;reflexivity.
 - rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - rewrite ArithmeticFusedDomainQuotation.capacity_rename,ArithmeticFusedZeroFrameActions.width_ren;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Qed.
Definition ready G F:=forall r:requirement,derives G (guard F r).
Definition terminal_cover G F v k C (M:ready G F) (H:derives G (state F v k C)):
 derives G (ArithmeticFusedTerminalEnvironment.covers (worker v) (terminal F)).
Proof. exact (covers G F v k C H (M frame_syntax) (M frame_worker) (M frame_normal) (M frame_entry)). Defined.
Definition interpreted_frame G F v k C (M:ready G F) (H:derives G (state F v k C)):
 derives G (ArithmeticSupportedEnvironmentFrame.frame (classes F) (source_prefix F) (target_prefix F) (destination F) (v 11)
 (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13)).
Proof. exact (interpreted G F v k C H (M class_model) (M destination_model) (M source_offsets) (M target_offsets)
 (M offset_source_syntax) (M offset_source_normal) (M offset_target_syntax) (M offset_target_normal) (M offset_source_depth)
 (M offset_target_depth) (M offset_source_seed) (M offset_target_seed) (M offset_typing_capacity)). Defined.
Section Leaf.
Variables (G:list formula) (F:family) (v:nat->term) (k C a i:term).
Hypothesis M:ready G F.
Hypothesis H:derives G (state F v k C).
Hypothesis N:derives G (ArithmeticFusedZeroTypedApplication.grade (origin F) a i).
Let cov:=terminal_cover G F v k C M H.
Let env:=terminal_environment G F v k C H (M terminal_model) cov.
Let ctx:=scope_data G F v k C H.
Let natural:derives G (ArithmeticFusedZeroTypedApplication.grade (terminal F) a i):=
 ArithmeticJointStructuralCases.original_fact G (origin F) (terminal F) Natural [a;i] (M origin_model) (M terminal_model) (M source_syntax) N.
Definition sort (T:derives G (typing (origin F) k C (unary TSort a) (unary TSort (nc 0)))):
 derives G (result F k C (unary TSort a) (unary TSort (nc 0)) (v 12) (v 13) (v 14)).
Proof.
 assert (extend:forall t,derives G (Le t (raw F))->derives G (Le t (width F))) by
 (intros t Ht;eapply transitive;[exact Ht|apply ArithmeticFusedZeroApplicationRoom.data_cover]).
 pose proof (extend _ (ArithmeticFusedZeroBinderClosure.source_field _ _ _ _ _ _ 2 _ T (M source_width))) as ba.
 pose proof (extend _ (ArithmeticFusedZeroBinderClosure.source_field _ _ _ _ _ _ 3 _ T (M source_width))) as bz.
 pose proof (extend _ (and_left _ _ _ ctx)) as bn. pose proof (extend _ (and_right _ _ _ (and_right _ _ _ ctx))) as be.
 eapply ArithmeticJointStructuralCases.sort;[exact (M terminal_model)|exact (M destination_model)|exact (M terminal_syntax)|exact (M terminal_normal)|
 eapply and_right;exact env|do 6 eapply and_right;exact H|exact natural|exact ba|exact bz| | |].
 - apply (ArithmeticFusedZeroBinderRoom.replacing _ (terminal F) (width F));[exact (M binder_worker)|exact bn|exact be|exact ba|apply ArithmeticFusedZeroBinderRoom.plain;exact ba].
 - apply (ArithmeticFusedZeroBinderRoom.replacing _ (terminal F) (width F));[exact (M binder_worker)|exact bn|exact be|exact bz|apply ArithmeticFusedZeroBinderRoom.plain;exact bz].
 - apply (ArithmeticFusedZeroBinderRoom.typing _ (destination F) (width F) (data F));[exact (M binder_typing)|exact bn|exact (target_context_bound _ _ _ _ _ H)|
 apply ArithmeticFusedZeroBinderRoom.plain;exact ba|apply ArithmeticFusedZeroBinderRoom.plain;exact bz].
Defined.
Definition variable A (T:derives G (typing (origin F) k C (unary TVar a) A)) (lookup_old:derives G (lookup (origin F) C i A)) (index:derives G (Le (Succ i) k)):
 derives G (result F k C (unary TVar a) A (v 12) (v 13) (v 14)).
Proof.
 pose proof (ArithmeticFusedZeroVariable.witness G (origin F) (classes F) (source_prefix F) (target_prefix F) (worker v) (terminal F) (destination F) (v 11) Zero
 (source_scope F) (source_context F) (target_scope F) (target_context F) (v 8) k C (v 12) (v 13) (v 14) i A (interpreted_frame _ _ _ _ _ M H)
 (environment _ _ _ _ _ H) (local_conditions _ _ _ _ _ H) (M terminal_model) cov index lookup_old) as W.
 exact (ArithmeticFusedZeroVariable.variable G (origin F) (classes F) (terminal F) (destination F) (raw F) k C (v 12) (v 13) (v 14) a i A (v 11)
 (M origin_model) (M terminal_model) (M destination_model) (M terminal_syntax) (M terminal_normal) (M old_scope) (M old_normal) (M source_width)
 (M output_syntax) (M output_worker) (M binder_worker) ctx (and_left _ _ _ env) (and_right _ _ _ env) natural T W).
Defined.
End Leaf.
End ArithmeticFusedZeroFrameLeaves.
Print Assumptions ArithmeticFusedZeroFrameLeaves.sort.
Print Assumptions ArithmeticFusedZeroFrameLeaves.variable.
