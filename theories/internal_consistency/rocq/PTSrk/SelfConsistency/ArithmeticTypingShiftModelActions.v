(** Substitution and boundedness of the literal typing-shift model package. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticEquality ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCallSyntax ArithmeticCheckerFacts ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticPositiveSyntax ArithmeticPositiveActions ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticContextInsertionSyntax ArithmeticContextInsertionBounds ArithmeticInsertionBaseSyntax ArithmeticTypingShiftSetup ArithmeticNormalizedProgram ArithmeticWorkerConstructionModelActions ArithmeticReadbackScopeBounds ArithmeticScopeCarrier ArithmeticShiftEnvelopes ArithmeticSubstitutionTransportCarrier ArithmeticLookupShiftSetup ArithmeticReadbackShiftSetup ArithmeticNormalCallBounds.
Module ArithmeticTypingShiftModelActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveActions.ArithmeticPositiveActions ArithmeticFiniteSetActions.ArithmeticFiniteSetActions ArithmeticHornModelSubstitution.ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.ArithmeticLeastModelSubstitution ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Lemma base_subst V T n s : substitute (lift_subst s)
 (ArithmeticContextInsertionSyntax.base_operator (shift_term V) (shift_term T) (shift_term n))=
 ArithmeticContextInsertionSyntax.base_operator (shift_term (subst_term s V)) (shift_term (subst_term s T)) (shift_term (subst_term s n)).
Proof.
 unfold ArithmeticContextInsertionSyntax.base_operator;rewrite witnesses_subst,lift_shift.
 cbn [substitute];rewrite ArithmeticContextInsertionSyntax.base_point_subst,!lifted_up,!lift_shift;
 cbn [subst_term lifts lift_subst];reflexivity.
Qed.
Lemma lift_operator_subst V S m s : substitute (ElementaryArithmeticSyntax.lift_subst s)
 (ArithmeticContextInsertionSyntax.lift_operator (shift_term V) (shift_term S) (shift_term m))=
 ArithmeticContextInsertionSyntax.lift_operator (shift_term (subst_term s V)) (shift_term (subst_term s S)) (shift_term (subst_term s m)).
Proof.
 unfold ArithmeticContextInsertionSyntax.lift_operator;rewrite witnesses_subst,lift_shift.
 cbn [substitute subst_formula];rewrite !ArithmeticContextInsertionBounds.query_subst,ArithmeticCheckerFacts.fact_subst,!lifted_up,!lift_shift;
 cbn [map subst_term lifts ElementaryArithmeticSyntax.lift_subst];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity.
Qed.
Lemma insertion_model_subst V S m T n I r s : subst_formula s (ArithmeticContextInsertionSyntax.model V S m T n I r)=
 ArithmeticContextInsertionSyntax.model (subst_term s V) (subst_term s S) (subst_term s m) (subst_term s T) (subst_term s n) (subst_term s I) (subst_term s r).
Proof. unfold ArithmeticContextInsertionSyntax.model;rewrite least_subst;
 unfold ArithmeticContextInsertionSyntax.operator;cbn [substitute];rewrite base_subst,lift_operator_subst;reflexivity. Qed.
Lemma insertion_model_bounded V S m T n I r : bounded (ArithmeticContextInsertionSyntax.model V S m T n I r).
Proof. apply least_bounded,ArithmeticContextInsertionSyntax.operator_bounded. Qed.
Lemma table_subst seed M Q X T H s : subst_formula s (ArithmeticInsertionBaseSyntax.table seed M Q X T H)=
 ArithmeticInsertionBaseSyntax.table (subst_term s seed) (subst_term s M) (subst_term s Q) (subst_term s X) (subst_term s T) (subst_term s H).
Proof.
 unfold ArithmeticInsertionBaseSyntax.table;rewrite realizes_subst;
 unfold ArithmeticInsertionBaseSyntax.property;rewrite ArithmeticInsertionBaseSyntax.entries_subst,!lift_shift;reflexivity.
Qed.
Lemma original_limit_subst z m f : subst_term f (original_limit z m)=original_limit (subst_term f z) (subst_term f m).
Proof. unfold original_limit;cbn [subst_term];rewrite ArithmeticSubstitutionTransportCarrier.limit_subst,ArithmeticLookupShiftSetup.target_limit_subst;reflexivity. Qed.
Lemma auxiliary_limit_subst b z m w f : subst_term f (auxiliary_limit b z m w)=
 auxiliary_limit (subst_term f b) (subst_term f z) (subst_term f m) (subst_term f w).
Proof. unfold auxiliary_limit,ArithmeticNormalizedProgram.query;cbn [subst_term];
 rewrite ArithmeticReadbackShiftSetup.auxiliary_limit_subst,!invoke_subst;
 unfold ArithmeticNormalCallBounds.both_head,ArithmeticNormalizedProgram.query;rewrite ?invoke_subst;reflexivity. Qed.
Lemma conditions_bounded P : bounded (conditions P).
Proof.
 unfold conditions.
 apply bounded_and;[apply original_model_bounded|].
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
 do 6 (apply bounded_and;[apply original_model_bounded|]).
 apply bounded_and;[apply ArithmeticWorkerConstructionModelActions.normalized_bounded|].
 apply bounded_and;[apply ArithmeticInsertionBaseSyntax.table_bounded|].
 apply bounded_and;[apply insertion_model_bounded|].
 repeat apply bounded_and;constructor.
Qed.
Lemma conditions_subst P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof.
 destruct P;unfold conditions,subst_parameters,map_parameters;
 cbn [src_bound src_original src_aux scope_bound scope_table repl_bound repl_table lookup_bound lookup_table shift_bound shift_table context_bound context_table out_bound out_original out_aux_bound out_aux base_table insert_table subst_formula].
 rewrite !original_model_subst,!ArithmeticWorkerConstructionModelActions.normalized_subst,insertion_model_subst,table_subst,
 ArithmeticReadbackScopeBounds.limit_subst,!ArithmeticScopeCarrier.scope_limit_subst,ArithmeticShiftEnvelopes.limit_subst,
 ArithmeticContextInsertionBounds.limit_subst,original_limit_subst,auxiliary_limit_subst;reflexivity.
Qed.
End ArithmeticTypingShiftModelActions.
Print Assumptions ArithmeticTypingShiftModelActions.conditions_bounded.
Print Assumptions ArithmeticTypingShiftModelActions.conditions_subst.
