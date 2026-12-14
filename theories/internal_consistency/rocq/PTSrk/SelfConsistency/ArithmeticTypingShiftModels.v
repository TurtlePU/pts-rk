(** Compose the previously checked model interfaces in one acyclic carrier
    order. Each projection's conditions are derived from explicit joint bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticContextInsertionSyntax
  ArithmeticInsertionBaseSyntax ArithmeticReadbackScopeBounds ArithmeticReadbackShiftSetup ArithmeticSubstitutionTransportCarrier
  ArithmeticLookupShiftSetup ArithmeticNormalCallBounds.
From PTSrk.SelfConsistency Require Import ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticCallEnvelope
  ArithmeticInsertionScopeSetup ArithmeticTypingShiftSetup.
Module ArithmeticTypingShiftModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
  ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Definition replacement_lookup_bound G P (H:derives G (conditions P)) :
  derives G (Le (repl_bound P) (lookup_bound P)).
Proof. exact (ArithmeticScopeCarrier.carrier_bound G _ _ (lookup_capacity G P H)). Defined.
Definition shift_limit_monotone G b c (H:derives G (Le b c)) :
  derives G (Le (ArithmeticShiftEnvelopes.limit b) (ArithmeticShiftEnvelopes.limit c)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_monotone,ArithmeticShiftEnvelopes.monotone;exact H. Defined.
Definition replacement_shift_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticShiftEnvelopes.limit (repl_bound P)) (shift_bound P)).
Proof. eapply transitive;[apply shift_limit_monotone;exact (replacement_lookup_bound G P H)|exact (shift_capacity G P H)]. Defined.
Definition substitution_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (shift_bound P)) (out_bound P)).
Proof. eapply transitive;[apply extend_right|exact (original_capacity G P H)]. Defined.
Definition lookup_target_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticLookupShiftSetup.target_limit (context_bound P)) (out_bound P)).
Proof. eapply transitive;[apply extend_left|exact (original_capacity G P H)]. Defined.
Definition readback_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticReadbackShiftSetup.auxiliary_limit (src_bound P) (shift_bound P)) (out_aux_bound P)).
Proof. eapply transitive;[apply extend_right|exact (auxiliary_capacity G P H)]. Defined.
Definition external_capacity G P (H:derives G (conditions P)) : derives G (Le (out_bound P) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (auxiliary_capacity G P H)].
  unfold auxiliary_limit;eapply transitive;[|apply extend_left];apply extend_right.
Defined.
Definition typing_capacity G P (H:derives G (conditions P)) :
  derives G (Le (query Typing [context_bound P;context_bound P;context_bound P;context_bound P]) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (auxiliary_capacity G P H)].
  unfold auxiliary_limit;eapply transitive;[|apply extend_left];eapply transitive;[|apply extend_left];apply extend_right.
Defined.
Definition wf_capacity G P (H:derives G (conditions P)) :
  derives G (Le (query Wf [context_bound P;context_bound P]) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (auxiliary_capacity G P H)].
  unfold auxiliary_limit;eapply transitive;[|apply extend_left];eapply transitive;[|apply extend_left];
    eapply transitive;[|apply extend_left];apply extend_right.
Defined.
Definition normal_capacity G P (H:derives G (conditions P)) :
  derives G (Le (ArithmeticNormalCallBounds.both_head (context_bound P) (context_bound P)) (out_aux_bound P)).
Proof.
  eapply transitive;[|exact (auxiliary_capacity G P H)].
  unfold auxiliary_limit;eapply transitive;[|apply extend_left];eapply transitive;[|apply extend_left];
    eapply transitive;[|apply extend_left];apply extend_left.
Defined.
Definition readback_parameters P:=ArithmeticReadbackShiftSetup.ReadbackShiftParameters
  (src_bound P) (src_original P) (src_aux P) (scope_bound P) (scope_table P) (repl_bound P) (repl_table P) (shift_bound P) (shift_table P) (out_bound P) (out_original P) (out_aux_bound P) (out_aux P).
Definition insertion_parameters P:=ArithmeticInsertionScopeSetup.InsertionScopeParameters
  (repl_bound P) (repl_table P) (shift_bound P) (shift_table P) (context_bound P) (context_table P)
  (context_bound P) (insert_table P) (out_aux_bound P) (out_aux P) (base_table P).
Definition readback_conditions G P (H:derives G (conditions P)) :
  derives G (ArithmeticReadbackShiftSetup.conditions (readback_parameters P)).
Proof.
  unfold ArithmeticReadbackShiftSetup.conditions,readback_parameters;cbn [ArithmeticReadbackShiftSetup.src_bound ArithmeticReadbackShiftSetup.src_original ArithmeticReadbackShiftSetup.src_aux ArithmeticReadbackShiftSetup.scope_bound ArithmeticReadbackShiftSetup.scope_table ArithmeticReadbackShiftSetup.repl_bound ArithmeticReadbackShiftSetup.repl_table ArithmeticReadbackShiftSetup.shift_bound ArithmeticReadbackShiftSetup.shift_table ArithmeticReadbackShiftSetup.out_bound ArithmeticReadbackShiftSetup.out_original ArithmeticReadbackShiftSetup.out_aux_bound ArithmeticReadbackShiftSetup.out_aux].
  apply and_intro;[exact (source_original G P H)|].
  apply and_intro;[exact (source_auxiliary G P H)|].
  apply and_intro;[exact (scope_original G P H)|].
  apply and_intro;[exact (replacement_original G P H)|].
  apply and_intro;[exact (shift_original G P H)|].
  apply and_intro;[exact (target_original G P H)|].
  apply and_intro;[exact (target_auxiliary G P H)|].
  apply and_intro;[exact (scope_capacity G P H)|].
  apply and_intro;[exact (replacement_capacity G P H)|].
  apply and_intro;[exact (replacement_shift_capacity G P H)|].
  apply and_intro;[exact (substitution_capacity G P H)|].
  apply and_intro;[exact (readback_capacity G P H)|].
  apply eq_reflexivity.
Defined.
Definition insertion_conditions G P (H:derives G (conditions P)) :
  derives G (ArithmeticInsertionScopeSetup.conditions (insertion_parameters P)).
Proof.
  unfold ArithmeticInsertionScopeSetup.conditions,insertion_parameters;cbn [ArithmeticInsertionScopeSetup.src_bound ArithmeticInsertionScopeSetup.src_table ArithmeticInsertionScopeSetup.shift_bound ArithmeticInsertionScopeSetup.shift_table ArithmeticInsertionScopeSetup.context_bound ArithmeticInsertionScopeSetup.context_table ArithmeticInsertionScopeSetup.insert_bound ArithmeticInsertionScopeSetup.insert_table ArithmeticInsertionScopeSetup.aux_bound ArithmeticInsertionScopeSetup.aux_table ArithmeticInsertionScopeSetup.base_table].
  apply and_intro;[exact (replacement_original G P H)|].
  apply and_intro;[exact (shift_original G P H)|].
  apply and_intro;[exact (context_original G P H)|].
  apply and_intro;[exact (insertion_model G P H)|].
  apply and_intro;[exact (base_certificate G P H)|].
  apply and_intro;[exact (replacement_shift_capacity G P H)|].
  apply and_intro;[exact (shift_context_capacity G P H)|].
  apply and_intro;[exact (context_capacity G P H)|].
  apply and_intro;[exact (context_capacity G P H)|].
  apply eq_reflexivity.
Defined.
End ArithmeticTypingShiftModels.
Print Assumptions ArithmeticTypingShiftModels.readback_conditions.
Print Assumptions ArithmeticTypingShiftModels.insertion_conditions.
