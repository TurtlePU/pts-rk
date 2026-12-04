(** Acyclic carriers for the literal direct-offset typing setup. The origin
    typing bound, binder amount, worker Shift cover and prefix-data floor
    are separate inputs; no constructed helper feeds back into an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticScopeCarrier ArithmeticReadbackScopeBounds ArithmeticNormalCarrier ArithmeticStandardBounds ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticSerializationBounds ArithmeticRawSubstitutionBounds ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticNormalOffsetTransfer ArithmeticWeakOffsetSetup ArithmeticTermTowerBounds ArithmeticFixedStandardReadback ArithmeticContextInsertionBounds ArithmeticOffsetLookupBudget ArithmeticNormalizedProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticHeadOffsetSetup ArithmeticStandardOffsetSetup ArithmeticTypingOffsetParameters.
Module ArithmeticTypingOffsetLimits.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.
Definition scope (C d W F:term):=(Add (ArithmeticScopeCarrier.scope_limit (Add C C)) (ArithmeticReadbackScopeBounds.limit C C)).
Definition standard_source (C d W F:term):=(Add (ArithmeticNormalCarrier.limit C) d).
Definition old_path (C d W F:term):=(ArithmeticStandardBounds.limit (standard_source C d W F)).
Definition input (C d W F:term):=(Add (ArithmeticScopeCarrier.scope_limit (standard_source C d W F)) (Add (ArithmeticReadbackScopeBounds.limit Zero (old_path C d W F)) (Add (ArithmeticReadbackScopeBounds.limit (standard_source C d W F) (standard_source C d W F)) (Add (ArithmeticScopeCarrier.scope_limit (scope C d W F)) (Add d F))))).
Definition offset (C d W F:term):=(ArithmeticOffsetShiftEnvelopes.limit (input C d W F)).
Definition raw (C d W F:term):=(Add (ArithmeticInterchangeCarrier.limit (offset C d W F)) (Add (ArithmeticOffsetScopeOperations.limit (offset C d W F)) W)).
Definition compact_offset (C d W F:term):=(ArithmeticOffsetShiftEnvelopes.limit (raw C d W F)).
Definition compact_shift (C d W F:term):=(ArithmeticInterchangeCarrier.limit (compact_offset C d W F)).
Definition compact_scope (C d W F:term):=(Add (compact_shift C d W F) (ArithmeticScopeCarrier.scope_limit (compact_offset C d W F))).
Definition compact (C d W F:term):=(Add (ArithmeticSerializationBounds.limit (compact_scope C d W F)) (ArithmeticRawSubstitutionBounds.limit (raw C d W F) (compact_offset C d W F))).
Definition substitution_scope (C d W F:term):=(ArithmeticScopeCarrier.scope_limit (compact C d W F)).
Definition substitution_shift (C d W F:term):=(ArithmeticShiftEnvelopes.limit (substitution_scope C d W F)).
Definition substitution_target (C d W F:term):=(Add (ArithmeticSubstitutionTransportCarrier.limit (substitution_shift C d W F)) (ArithmeticNormalOffsetTransfer.syntax_bound (offset C d W F))).
Definition weak_aux (C d W F:term):=(Add (ArithmeticWeakOffsetSetup.auxiliary_limit (input C d W F) (offset C d W F)) (ArithmeticNormalOffsetTransfer.normal_bound (offset C d W F))).
Definition new_path (C d W F:term):=(ArithmeticStandardBounds.limit (Succ (Add (old_path C d W F) (offset C d W F)))).
Definition readback (C d W F:term):=(ArithmeticTermTowerBounds.iterate ArithmeticFixedStandardReadback.fixed_height (Add (Add (old_path C d W F) (offset C d W F)) (Add (old_path C d W F) (offset C d W F)))).
Definition context (C d W F:term):=(Add (offset C d W F) (ArithmeticContextInsertionBounds.limit (Add (scope C d W F) (input C d W F)))).
Definition output (C d W F:term):=(Add (substitution_target C d W F) (Add (ArithmeticNormalOffsetTransfer.syntax_bound (offset C d W F)) (Add (readback C d W F) (Add (ArithmeticOffsetLookupBudget.uniform (scope C d W F) (input C d W F) (offset C d W F) (context C d W F)) (Add (ArithmeticSerializationBounds.limit (raw C d W F)) (Add (ArithmeticSerializationBounds.limit (context C d W F)) (substitution_shift C d W F))))))).
Definition output_aux (C d W F:term):=(Add (ArithmeticNormalOffsetTransfer.normal_bound (offset C d W F)) (Add (readback C d W F) (Add (output C d W F) (Add (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [(context C d W F);(context C d W F);(context C d W F);(context C d W F)]) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [(context C d W F);(context C d W F)]))))).
Definition model_limit (C d W F:term):=(Add (scope C d W F) (Add (standard_source C d W F) (Add (old_path C d W F) (Add (input C d W F) (Add (offset C d W F) (Add (raw C d W F) (Add (compact_offset C d W F) (Add (compact_shift C d W F) (Add (compact_scope C d W F) (Add (compact C d W F) (Add (substitution_scope C d W F) (Add (substitution_shift C d W F) (Add (substitution_target C d W F) (Add (weak_aux C d W F) (Add (new_path C d W F) (Add (context C d W F) (Add (output C d W F) (output_aux C d W F)))))))))))))))))).
Definition substitution_instance C d W F RA RO TO RR RC TC RS RCS RK RP RU RV:=ArithmeticOffsetSubstitutionSetup.OffsetSubstitutionParameters
 (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (offset C d W F) (raw C d W F) RO TO RR)
 (input C d W F) RA (compact_offset C d W F) RC TC (compact_shift C d W F) RS
 (compact_scope C d W F) RCS (compact C d W F) RK (substitution_scope C d W F) RP
 (substitution_shift C d W F) RU (substitution_target C d W F) RV.
Definition standard_instance C d W F RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1:=ArithmeticStandardOffsetSetup.StandardOffsetParameters
 (ArithmeticHeadOffsetSetup.HeadOffsetParameters
  (ArithmeticWeakOffsetSetup.WeakOffsetParameters
   (substitution_instance C d W F RA RO TO RR RC TC RS RCS RK RP RU RV) NA (weak_aux C d W F) NV)
  (standard_source C d W F) RB NB)
 (old_path C d W F) H0 (old_path C d W F) T0 (new_path C d W F) H1 (new_path C d W F) T1.
Definition instance C R N d W F RZ RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1 RY NY I:=ArithmeticTypingOffsetParameters.TypingOffsetParameters
 (standard_instance C d W F RB NB H0 T0 RA NA RO TO RR RC TC RS RCS RK RP RU RV NV H1 T1)
 C R N (scope C d W F) RZ (context C d W F) I (output C d W F) RY (output_aux C d W F) NY d.
Ltac sum_cover := first [apply reflexive|lazymatch goal with
 | |-derives ?G (Le ?a (Add ?b ?c)) => first
   [refine (transitive G a b (Add b c) _ (extend_right G b c));sum_cover
   |refine (transitive G a c (Add b c) _ (extend_left G b c));sum_cover]
 end].
Definition scope_cover_0 G C d W F : derives G (Le (ArithmeticScopeCarrier.scope_limit (Add C C)) (scope C d W F)).
Proof. unfold scope;sum_cover. Defined.
Definition scope_cover_1 G C d W F : derives G (Le (ArithmeticReadbackScopeBounds.limit C C) (scope C d W F)).
Proof. unfold scope;sum_cover. Defined.
Definition standard_source_cover_0 G C d W F : derives G (Le (ArithmeticNormalCarrier.limit C) (standard_source C d W F)).
Proof. unfold standard_source;sum_cover. Defined.
Definition standard_source_cover_1 G C d W F : derives G (Le d (standard_source C d W F)).
Proof. unfold standard_source;sum_cover. Defined.
Definition input_cover_0 G C d W F : derives G (Le (ArithmeticScopeCarrier.scope_limit (standard_source C d W F)) (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition input_cover_1 G C d W F : derives G (Le (ArithmeticReadbackScopeBounds.limit Zero (old_path C d W F)) (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition input_cover_2 G C d W F : derives G (Le (ArithmeticReadbackScopeBounds.limit (standard_source C d W F) (standard_source C d W F)) (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition input_cover_3 G C d W F : derives G (Le (ArithmeticScopeCarrier.scope_limit (scope C d W F)) (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition input_cover_4 G C d W F : derives G (Le d (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition input_cover_5 G C d W F : derives G (Le F (input C d W F)).
Proof. unfold input;sum_cover. Defined.
Definition raw_cover_0 G C d W F : derives G (Le (ArithmeticInterchangeCarrier.limit (offset C d W F)) (raw C d W F)).
Proof. unfold raw;sum_cover. Defined.
Definition raw_cover_1 G C d W F : derives G (Le (ArithmeticOffsetScopeOperations.limit (offset C d W F)) (raw C d W F)).
Proof. unfold raw;sum_cover. Defined.
Definition raw_cover_2 G C d W F : derives G (Le W (raw C d W F)).
Proof. unfold raw;sum_cover. Defined.
Definition compact_scope_cover_0 G C d W F : derives G (Le (compact_shift C d W F) (compact_scope C d W F)).
Proof. unfold compact_scope;sum_cover. Defined.
Definition compact_scope_cover_1 G C d W F : derives G (Le (ArithmeticScopeCarrier.scope_limit (compact_offset C d W F)) (compact_scope C d W F)).
Proof. unfold compact_scope;sum_cover. Defined.
Definition compact_cover_0 G C d W F : derives G (Le (ArithmeticSerializationBounds.limit (compact_scope C d W F)) (compact C d W F)).
Proof. unfold compact;sum_cover. Defined.
Definition compact_cover_1 G C d W F : derives G (Le (ArithmeticRawSubstitutionBounds.limit (raw C d W F) (compact_offset C d W F)) (compact C d W F)).
Proof. unfold compact;sum_cover. Defined.
Definition substitution_target_cover_0 G C d W F : derives G (Le (ArithmeticSubstitutionTransportCarrier.limit (substitution_shift C d W F)) (substitution_target C d W F)).
Proof. unfold substitution_target;sum_cover. Defined.
Definition substitution_target_cover_1 G C d W F : derives G (Le (ArithmeticNormalOffsetTransfer.syntax_bound (offset C d W F)) (substitution_target C d W F)).
Proof. unfold substitution_target;sum_cover. Defined.
Definition weak_aux_cover_0 G C d W F : derives G (Le (ArithmeticWeakOffsetSetup.auxiliary_limit (input C d W F) (offset C d W F)) (weak_aux C d W F)).
Proof. unfold weak_aux;sum_cover. Defined.
Definition weak_aux_cover_1 G C d W F : derives G (Le (ArithmeticNormalOffsetTransfer.normal_bound (offset C d W F)) (weak_aux C d W F)).
Proof. unfold weak_aux;sum_cover. Defined.
Definition context_cover_0 G C d W F : derives G (Le (offset C d W F) (context C d W F)).
Proof. unfold context;sum_cover. Defined.
Definition context_cover_1 G C d W F : derives G (Le (ArithmeticContextInsertionBounds.limit (Add (scope C d W F) (input C d W F))) (context C d W F)).
Proof. unfold context;sum_cover. Defined.
Definition output_cover_0 G C d W F : derives G (Le (substitution_target C d W F) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_1 G C d W F : derives G (Le (ArithmeticNormalOffsetTransfer.syntax_bound (offset C d W F)) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_2 G C d W F : derives G (Le (readback C d W F) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_3 G C d W F : derives G (Le (ArithmeticOffsetLookupBudget.uniform (scope C d W F) (input C d W F) (offset C d W F) (context C d W F)) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_4 G C d W F : derives G (Le (ArithmeticSerializationBounds.limit (raw C d W F)) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_5 G C d W F : derives G (Le (ArithmeticSerializationBounds.limit (context C d W F)) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_cover_6 G C d W F : derives G (Le (substitution_shift C d W F) (output C d W F)).
Proof. unfold output;sum_cover. Defined.
Definition output_aux_cover_0 G C d W F : derives G (Le (ArithmeticNormalOffsetTransfer.normal_bound (offset C d W F)) (output_aux C d W F)).
Proof. unfold output_aux;sum_cover. Defined.
Definition output_aux_cover_1 G C d W F : derives G (Le (readback C d W F) (output_aux C d W F)).
Proof. unfold output_aux;sum_cover. Defined.
Definition output_aux_cover_2 G C d W F : derives G (Le (output C d W F) (output_aux C d W F)).
Proof. unfold output_aux;sum_cover. Defined.
Definition output_aux_cover_3 G C d W F : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [(context C d W F);(context C d W F);(context C d W F);(context C d W F)]) (output_aux C d W F)).
Proof. unfold output_aux;sum_cover. Defined.
Definition output_aux_cover_4 G C d W F : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [(context C d W F);(context C d W F)]) (output_aux C d W F)).
Proof. unfold output_aux;sum_cover. Defined.
Definition model_limit_cover_0 G C d W F : derives G (Le (scope C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_1 G C d W F : derives G (Le (standard_source C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_2 G C d W F : derives G (Le (old_path C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_3 G C d W F : derives G (Le (input C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_4 G C d W F : derives G (Le (offset C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_5 G C d W F : derives G (Le (raw C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_6 G C d W F : derives G (Le (compact_offset C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_7 G C d W F : derives G (Le (compact_shift C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_8 G C d W F : derives G (Le (compact_scope C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_9 G C d W F : derives G (Le (compact C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_10 G C d W F : derives G (Le (substitution_scope C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_11 G C d W F : derives G (Le (substitution_shift C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_12 G C d W F : derives G (Le (substitution_target C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_13 G C d W F : derives G (Le (weak_aux C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_14 G C d W F : derives G (Le (new_path C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_15 G C d W F : derives G (Le (context C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_16 G C d W F : derives G (Le (output C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
Definition model_limit_cover_17 G C d W F : derives G (Le (output_aux C d W F) (model_limit C d W F)).
Proof. unfold model_limit;sum_cover. Defined.
End ArithmeticTypingOffsetLimits.
Print Assumptions ArithmeticTypingOffsetLimits.model_limit_cover_0.
