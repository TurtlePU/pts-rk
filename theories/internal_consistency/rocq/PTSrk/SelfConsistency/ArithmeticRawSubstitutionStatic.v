(** Reuse the proved raw-substitution construction with fixed model tables and varying scoped replacements. Static contains only existing models and numerical capacities; ready supplies the actual replacement scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticScopeCarrier ArithmeticSerializationBounds ArithmeticSerializationCarrier ArithmeticRawSubstitutionBounds.
Module ArithmeticRawSubstitutionStatic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup.
Definition static P:=And (model (source_bound P) (source_table P) (Succ (source_bound P))) (And (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)) (And (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)) (And (model (scope_bound P) (scope_table P) (Succ (scope_bound P))) (And (Le (shift_bound P) (scope_bound P)) (And (Le (ArithmeticScopeCarrier.scope_limit (offset_bound P)) (scope_bound P)) (And (model (target_bound P) (target_table P) (Succ (target_bound P))) (And (Le (ArithmeticSerializationBounds.limit (scope_bound P)) (target_bound P)) (And (Le (ArithmeticRawSubstitutionBounds.limit (source_bound P) (offset_bound P)) (target_bound P)) (Eq Zero Zero))))))))).
Lemma static_rename P f : rename_formula f (static P)=static (rename_parameters f P).
Proof. unfold static;cbn [rename_formula];rewrite !model_rename,ArithmeticOffsetShiftCoherenceSetup.conditions_rename,coherence_rename,ArithmeticOffsetShiftEnvelopes.limit_rename,ArithmeticScopeCarrier.scope_limit_rename,ArithmeticSerializationBounds.limit_rename,ArithmeticRawSubstitutionBounds.limit_rename;reflexivity. Qed.
Definition specialize P n v:=RawSubstitutionParameters (source_bound P) (source_table P) (offset_bound P) (offset_syntax P) (offset_table P) (shift_bound P) (shift_table P) (scope_bound P) (scope_table P) (target_bound P) (target_table P) n v.
Lemma specialize_rename P n v f : rename_parameters f (specialize P n v)=specialize (rename_parameters f P) (rename_term f n) (rename_term f v).
Proof. destruct P;reflexivity. Qed.
Lemma specialize_subst P n v f : subst_parameters f (specialize P n v)=specialize (subst_parameters f P) (subst_term f n) (subst_term f v).
Proof. destruct P;reflexivity. Qed.
Definition source_model G P (H:derives G (static P)) : derives G (model (source_bound P) (source_table P) (Succ (source_bound P))).
Proof. exact (and_left _ _ _ H). Defined.
Definition coherence_conditions G P (H:derives G (static P)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (coherence P)).
Proof. eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition offset_capacity G P (H:derives G (static P)) : derives G (Le (ArithmeticOffsetShiftEnvelopes.limit (source_bound P)) (offset_bound P)).
Proof. eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_model G P (H:derives G (static P)) : derives G (model (scope_bound P) (scope_table P) (Succ (scope_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition shift_capacity G P (H:derives G (static P)) : derives G (Le (shift_bound P) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition scope_capacity G P (H:derives G (static P)) : derives G (Le (ArithmeticScopeCarrier.scope_limit (offset_bound P)) (scope_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition target_model G P (H:derives G (static P)) : derives G (model (target_bound P) (target_table P) (Succ (target_bound P))).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition serialization_capacity G P (H:derives G (static P)) : derives G (Le (ArithmeticSerializationBounds.limit (scope_bound P)) (target_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition substitution_capacity G P (H:derives G (static P)) : derives G (Le (ArithmeticRawSubstitutionBounds.limit (source_bound P) (offset_bound P)) (target_bound P)).
Proof. eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; eapply and_right in H; exact (and_left _ _ _ H). Defined.
Definition ready G P n v (HM:derives G (static P)) (HV:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;v])) : derives G (conditions (specialize P n v)).
Proof. unfold conditions;apply and_intro;[exact (source_model G P HM)|].
 apply and_intro;[exact (coherence_conditions G P HM)|].
 apply and_intro;[exact (offset_capacity G P HM)|].
 apply and_intro;[exact (scope_model G P HM)|].
 apply and_intro;[exact (shift_capacity G P HM)|].
 apply and_intro;[exact (scope_capacity G P HM)|].
 apply and_intro;[exact (target_model G P HM)|].
 apply and_intro;[exact (serialization_capacity G P HM)|].
 apply and_intro;[exact (substitution_capacity G P HM)|].
 apply and_intro;[exact HV|apply eq_reflexivity]. Defined.
Definition from_conditions G P (HM:derives G (conditions P)) : derives G (static P).
Proof. unfold static;apply and_intro;[exact (ArithmeticRawSubstitutionSetup.source_model G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.coherence_conditions G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.offset_capacity G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.scope_model G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.shift_capacity G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.scope_capacity G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.target_model G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.serialization_capacity G P HM)|].
 apply and_intro;[exact (ArithmeticRawSubstitutionSetup.substitution_capacity G P HM)|].
 apply eq_reflexivity. Defined.
Definition source_to_target G P (HM:derives G (static P)) : derives G (Le (source_bound P) (target_bound P)).
Proof.
 eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|].
 eapply transitive;[exact (offset_capacity G P HM)|].
 eapply transitive;[exact (ArithmeticScopeCarrier.carrier_bound G _ _ (scope_capacity G P HM))|].
 eapply transitive;[apply ArithmeticSerializationCarrier.carrier_bound|exact (serialization_capacity G P HM)]. Defined.

End ArithmeticRawSubstitutionStatic.
