(** Acyclic elementary carriers, computed before any target model is chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticShiftEnvelopes ArithmeticVariableListBounds ArithmeticSingleEnvironmentBounds ArithmeticInterchangeCarrier ArithmeticEnvironmentMapSetup ArithmeticEnvironmentAlignmentSetup ArithmeticEnvironmentLookupShiftConstruction ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentBounds ArithmeticWorkerSourceScope ArithmeticWorkerTransportOutput ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportResults ArithmeticWorkerConstructionSetup.
Module ArithmeticWorkerConstructionLimits.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Lemma add_rename f a b : rename_term f (Add a b)=Add (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Lemma successor_rename f a : rename_term f (Succ a)=Succ (rename_term f a). Proof. reflexivity. Qed.
Definition scope_limit Q:=ArithmeticWorkerSourceScope.limit Q.
Lemma scope_limit_rename Q f : rename_term f (scope_limit Q)=scope_limit (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold scope_limit,query;rewrite ArithmeticWorkerSourceScope.limit_rename;reflexivity. Qed.
Definition root_base Q:=Add (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound Q))) (Add (ArithmeticWorkerTransportOutput.shift_limit (scope_limit Q)) (ArithmeticVariableListBounds.limit (scope_limit Q))).
Lemma root_base_rename Q f : rename_term f (root_base Q)=root_base (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold root_base,query;rewrite !add_rename,!successor_rename,ArithmeticWorkerTransportOutput.shift_limit_rename,ArithmeticVariableListBounds.limit_rename,!scope_limit_rename;reflexivity. Qed.
Definition root_source Q:=ArithmeticSingleEnvironmentBounds.limit (root_base Q).
Lemma root_source_rename Q f : rename_term f (root_source Q)=root_source (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold root_source,query;rewrite ArithmeticSingleEnvironmentBounds.limit_rename,root_base_rename;reflexivity. Qed.
Definition lift_offset Q:=ArithmeticIteratedEnvironmentBounds.offset_limit (root_base Q).
Lemma lift_offset_rename Q f : rename_term f (lift_offset Q)=lift_offset (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold lift_offset,query;rewrite ArithmeticIteratedEnvironmentBounds.offset_limit_rename,root_base_rename;reflexivity. Qed.
Definition lift_map Q:=ArithmeticIteratedEnvironmentBounds.map_limit (root_base Q) (root_source Q).
Lemma lift_map_rename Q f : rename_term f (lift_map Q)=lift_map (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold lift_map,query;rewrite ArithmeticIteratedEnvironmentBounds.map_limit_rename,root_base_rename,root_source_rename;reflexivity. Qed.
Definition lift_completion Q:=ArithmeticIteratedEnvironmentBounds.completion_limit (root_base Q) (root_source Q).
Lemma lift_completion_rename Q f : rename_term f (lift_completion Q)=lift_completion (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold lift_completion,query;rewrite ArithmeticIteratedEnvironmentBounds.completion_limit_rename,root_base_rename,root_source_rename;reflexivity. Qed.
Definition lift_target Q:=ArithmeticIteratedEnvironmentBounds.target_limit (root_base Q) (root_source Q).
Lemma lift_target_rename Q f : rename_term f (lift_target Q)=lift_target (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold lift_target,query;rewrite ArithmeticIteratedEnvironmentBounds.target_limit_rename,root_base_rename,root_source_rename;reflexivity. Qed.
Definition lift_append Q:=ArithmeticIteratedEnvironmentBounds.append_limit (root_base Q) (root_source Q).
Lemma lift_append_rename Q f : rename_term f (lift_append Q)=lift_append (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold lift_append,query;rewrite ArithmeticIteratedEnvironmentBounds.append_limit_rename,root_base_rename,root_source_rename;reflexivity. Qed.
Definition transport_syntax Q:=Add (ArithmeticHereditaryNormalSetup.syntax_bound Q) (Add (root_base Q) (lift_completion Q)).
Lemma transport_syntax_rename Q f : rename_term f (transport_syntax Q)=transport_syntax (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold transport_syntax,query;rewrite !add_rename,root_base_rename,lift_completion_rename;reflexivity. Qed.
Definition transport_worker Q:=Add (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound Q))) (Add (lift_target Q) (Add (lift_append Q) (Add (root_source Q) (ArithmeticWorkerTransportOutput.output_limit (scope_limit Q))))).
Lemma transport_worker_rename Q f : rename_term f (transport_worker Q)=transport_worker (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold transport_worker,query;rewrite !add_rename,!successor_rename,lift_target_rename,lift_append_rename,root_source_rename,ArithmeticWorkerTransportOutput.output_limit_rename,scope_limit_rename;reflexivity. Qed.
Definition composite_query Q:=invoke Shift [transport_worker Q;transport_worker Q;Add (Add (binary TPi (transport_worker Q) (transport_worker Q)) (binary TLam (transport_worker Q) (transport_worker Q))) (binary TApp (transport_worker Q) (transport_worker Q))].
Lemma composite_query_rename Q f : rename_term f (composite_query Q)=composite_query (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold composite_query,query;rewrite invoke_rename;cbn [map];rewrite !add_rename,!binary_rename,!transport_worker_rename;reflexivity. Qed.
Definition transport_completion Q:=Add (transport_syntax Q) (Add (ArithmeticInterchangeCarrier.limit (transport_worker Q)) (Add (invoke Natural [Zero;Zero]) (Add (composite_query Q) (invoke Scope [transport_worker Q;transport_worker Q])))).
Lemma transport_completion_rename Q f : rename_term f (transport_completion Q)=transport_completion (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold transport_completion,query;rewrite !add_rename,transport_syntax_rename,ArithmeticInterchangeCarrier.limit_rename,!invoke_rename;cbn [map];rewrite composite_query_rename,!transport_worker_rename;reflexivity. Qed.
Definition transport_map Q:=Add (ArithmeticEnvironmentMapSetup.map_limit (transport_worker Q)) (ArithmeticEnvironmentAlignmentSetup.limit (transport_worker Q)).
Lemma transport_map_rename Q f : rename_term f (transport_map Q)=transport_map (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold transport_map,query;rewrite add_rename,ArithmeticEnvironmentMapSetup.map_limit_rename,ArithmeticEnvironmentAlignmentSetup.limit_rename,!transport_worker_rename;reflexivity. Qed.
Definition transport_lookup Q:=ArithmeticEnvironmentLookupShiftConstruction.limit (transport_worker Q).
Lemma transport_lookup_rename Q f : rename_term f (transport_lookup Q)=transport_lookup (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold transport_lookup,query;rewrite ArithmeticEnvironmentLookupShiftConstruction.limit_rename,transport_worker_rename;reflexivity. Qed.
Definition destination Q:=Add (transport_worker Q) (Add (transport_lookup Q) (Add (query Replace [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q]) (Add (query Apply [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q]) (query SubstituteForm [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q])))).
Lemma destination_rename Q f : rename_term f (destination Q)=destination (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold destination,query;rewrite !add_rename,!invoke_rename;cbn [map];rewrite !transport_worker_rename,transport_lookup_rename;reflexivity. Qed.
Definition model_limit Q:=Add (scope_limit Q) (Add (root_base Q) (Add (root_source Q) (Add (lift_offset Q) (Add (lift_map Q) (Add (lift_completion Q) (Add (lift_append Q) (Add (lift_target Q) (Add (transport_syntax Q) (Add (transport_worker Q) (Add (transport_completion Q) (Add (transport_map Q) (Add (transport_lookup Q) (destination Q))))))))))))).
Lemma model_limit_rename Q f : rename_term f (model_limit Q)=model_limit (ArithmeticHereditaryNormalSetup.rename_parameters f Q).
Proof. unfold model_limit,query;rewrite !add_rename,scope_limit_rename,root_base_rename,root_source_rename,lift_offset_rename,lift_map_rename,lift_completion_rename,lift_append_rename,lift_target_rename,transport_syntax_rename,transport_worker_rename,transport_completion_rename,transport_map_rename,transport_lookup_rename,destination_rename;reflexivity. Qed.
Ltac sum_cover := first [apply reflexive|lazymatch goal with
 | |-derives ?G (Le ?a (Add ?b ?c)) => first
   [refine (transitive G a b (Add b c) _ (extend_right G b c));sum_cover
   |refine (transitive G a c (Add b c) _ (extend_left G b c));sum_cover]
 end].
Definition source_scope_cover G Q : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound Q) (scope_limit Q)).
Proof. unfold scope_limit,ArithmeticWorkerSourceScope.limit;sum_cover. Defined.
Definition normal_scope_cover G Q : derives G (Le (ArithmeticWorkerSourceScope.head_limit Q) (scope_limit Q)).
Proof. unfold scope_limit,ArithmeticWorkerSourceScope.limit;sum_cover. Defined.
Definition root_depth_cover G Q : derives G (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound Q))) (root_base Q)).
Proof. unfold root_base;sum_cover. Defined.
Definition root_shift_cover G Q : derives G (Le (ArithmeticWorkerTransportOutput.shift_limit (scope_limit Q)) (root_base Q)).
Proof. unfold root_base;sum_cover. Defined.
Definition root_identity_cover G Q : derives G (Le (ArithmeticVariableListBounds.limit (scope_limit Q)) (root_base Q)).
Proof. unfold root_base;sum_cover. Defined.
Definition source_syntax_cover G Q : derives G (Le (ArithmeticHereditaryNormalSetup.syntax_bound Q) (transport_syntax Q)).
Proof. unfold transport_syntax;sum_cover. Defined.
Definition base_syntax_cover G Q : derives G (Le (root_base Q) (transport_syntax Q)).
Proof. unfold transport_syntax;sum_cover. Defined.
Definition lift_syntax_cover G Q : derives G (Le (lift_completion Q) (transport_syntax Q)).
Proof. unfold transport_syntax;sum_cover. Defined.
Definition source_worker_cover G Q : derives G (Le (Succ (Succ (ArithmeticHereditaryNormalSetup.worker_bound Q))) (transport_worker Q)).
Proof. unfold transport_worker;sum_cover. Defined.
Definition lift_worker_cover G Q : derives G (Le (lift_target Q) (transport_worker Q)).
Proof. unfold transport_worker;sum_cover. Defined.
Definition lift_output_cover G Q : derives G (Le (lift_append Q) (transport_worker Q)).
Proof. unfold transport_worker;sum_cover. Defined.
Definition root_worker_cover G Q : derives G (Le (root_source Q) (transport_worker Q)).
Proof. unfold transport_worker;sum_cover. Defined.
Definition source_output_cover G Q : derives G (Le (ArithmeticWorkerTransportOutput.output_limit (scope_limit Q)) (transport_worker Q)).
Proof. unfold transport_worker;sum_cover. Defined.
Definition completion_syntax_cover G Q : derives G (Le (transport_syntax Q) (transport_completion Q)).
Proof. unfold transport_completion;sum_cover. Defined.
Definition completion_interchange_cover G Q : derives G (Le (ArithmeticInterchangeCarrier.limit (transport_worker Q)) (transport_completion Q)).
Proof. unfold transport_completion;sum_cover. Defined.
Definition completion_zero_cover G Q : derives G (Le (invoke Natural [Zero;Zero]) (transport_completion Q)).
Proof. unfold transport_completion;sum_cover. Defined.
Definition completion_composite_cover G Q : derives G (Le (composite_query Q) (transport_completion Q)).
Proof. unfold transport_completion;sum_cover. Defined.
Definition completion_scope_cover G Q : derives G (Le (invoke Scope [transport_worker Q;transport_worker Q]) (transport_completion Q)).
Proof. unfold transport_completion;sum_cover. Defined.
Definition map_cover G Q : derives G (Le (ArithmeticEnvironmentMapSetup.map_limit (transport_worker Q)) (transport_map Q)).
Proof. unfold transport_map;sum_cover. Defined.
Definition alignment_cover G Q : derives G (Le (ArithmeticEnvironmentAlignmentSetup.limit (transport_worker Q)) (transport_map Q)).
Proof. unfold transport_map;sum_cover. Defined.
Definition destination_worker_cover G Q : derives G (Le (transport_worker Q) (destination Q)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_lookup_cover G Q : derives G (Le (transport_lookup Q) (destination Q)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_replace_cover G Q : derives G (Le (query Replace [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q]) (destination Q)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_apply_cover G Q : derives G (Le (query Apply [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q]) (destination Q)).
Proof. unfold destination;sum_cover. Defined.
Definition destination_substitute_cover G Q : derives G (Le (query SubstituteForm [transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q;transport_worker Q]) (destination Q)).
Proof. unfold destination;sum_cover. Defined.
Definition lift_instance Q R1 T1 A O S U M F V I:=ArithmeticIteratedEnvironmentBounds.instance (root_base Q) (root_source Q) R1 T1 A O S U M F V I.
Definition transport_instance Q R2 T2 S2 M2 U2:=ArithmeticHereditaryNaturalitySetup.HereditaryNaturalityParameters (transport_syntax Q) (transport_worker Q) (transport_completion Q) (transport_map Q) R2 T2 S2 M2 (transport_lookup Q) U2.
Definition instance Q R0 R1 H1 A1 T1 A O S U M F V I R2 T2 S2 M2 U2 V2:=ArithmeticWorkerConstructionSetup.WorkerConstructionParameters Q (transport_instance Q R2 T2 S2 M2 U2) (lift_instance Q R1 T1 A O S U M F V I) (scope_limit Q) R0 (destination Q) V2 H1 A1.
End ArithmeticWorkerConstructionLimits.
Print Assumptions ArithmeticWorkerConstructionLimits.source_output_cover.
Print Assumptions ArithmeticWorkerConstructionLimits.destination_substitute_cover.
