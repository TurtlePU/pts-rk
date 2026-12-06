(** Compose actual source, offset and head-substitution tables into fixed common models. Normal, head and standard inclusions are internally derived from numerical capacities and literal least models; target scope also derives source scope. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticCountedModelCarrier ArithmeticHeadSubstitutionSetup ArithmeticStandardOffsetSetup ArithmeticStandardOffsetCarrier ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionStatic ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram ArithmeticOffsetSubstitutionSetup ArithmeticWeakSubstitutionSetup ArithmeticWeakOffsetSetup ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticPositiveMonotonicity ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardScopes.
Module ArithmeticCountedSubstitutionModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.

Definition raw P:=ArithmeticHeadSubstitutionSetup.raw (head_setup P).
Definition raw_static G P (HM:derives G (conditions P)) : derives G (ArithmeticRawSubstitutionStatic.static (raw P)).
Proof. exact (ArithmeticHeadSubstitutionSetup.raw_static G (head_setup P) (head_conditions G P HM)). Defined.
Definition raw_source_model G P (HM:derives G (conditions P)) : derives G (model (raw_source_bound P) (raw_source_table P) (Succ (raw_source_bound P))).
Proof. exact (ArithmeticHeadSubstitutionSetup.raw_source_model G (head_setup P) (head_conditions G P HM)). Defined.
Definition raw_scope_model G P (HM:derives G (conditions P)) : derives G (model (raw_scope_bound P) (raw_scope_table P) (Succ (raw_scope_bound P))).
Proof. exact (ArithmeticRawSubstitutionStatic.scope_model G (raw P) (raw_static G P HM)). Defined.
Definition raw_coherence G P (HM:derives G (conditions P)) : derives G (ArithmeticOffsetShiftCoherenceSetup.conditions (ArithmeticRawSubstitutionSetup.coherence (raw P))).
Proof. exact (ArithmeticRawSubstitutionStatic.coherence_conditions G (raw P) (raw_static G P HM)). Defined.
Definition raw_offset_original G P (HM:derives G (conditions P)) : derives G (model (raw_offset_bound P) (raw_offset_syntax P) (Succ (raw_offset_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.original_model G (ArithmeticRawSubstitutionSetup.coherence (raw P)) (raw_coherence G P HM)). Defined.
Definition raw_offset_model G P (HM:derives G (conditions P)) : derives G (ArithmeticOffsetShiftProgram.model (raw_offset_bound P) (raw_offset_syntax P) (Succ (raw_offset_bound P)) (raw_offset_table P) (Succ (raw_offset_bound P))).
Proof. exact (ArithmeticOffsetShiftCoherenceSetup.offset_model G (ArithmeticRawSubstitutionSetup.coherence (raw P)) (raw_coherence G P HM)). Defined.
Definition sub_model G P (HM:derives G (conditions P)) : derives G (model (sub_bound P) (sub_table P) (Succ (sub_bound P))).
Proof. exact (ArithmeticHeadSubstitutionSetup.substitution_model G (head_setup P) (head_conditions G P HM)). Defined.
Definition head_weak_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakSubstitutionSetup.conditions (ArithmeticHeadSubstitutionSetup.weak_setup (head_setup P))).
Proof. exact (ArithmeticHeadSubstitutionSetup.weak_conditions G (head_setup P) (head_conditions G P HM)). Defined.
Definition offset_weak_conditions G P (HM:derives G (conditions P)) : derives G (ArithmeticWeakOffsetSetup.conditions (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P))).
Proof. exact (ArithmeticStandardOffsetCarrier.weak_conditions G (offset_setup P) (offset_conditions G P HM)). Defined.
Definition head_original G P (HM:derives G (conditions P)) : derives G (model (head_original_bound P) (head_original_table P) (Succ (head_original_bound P))).
Proof. exact (ArithmeticWeakSubstitutionSetup.target_original G (ArithmeticHeadSubstitutionSetup.weak_setup (head_setup P)) (head_weak_conditions G P HM)). Defined.
Definition head_normal G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (head_aux_bound P) (head_original_table P) (Succ (head_original_bound P)) (head_aux P) (Succ (head_aux_bound P))).
Proof. exact (ArithmeticWeakSubstitutionSetup.target_auxiliary G (ArithmeticHeadSubstitutionSetup.weak_setup (head_setup P)) (head_weak_conditions G P HM)). Defined.
Definition head_normal_included G P (HM:derives G (conditions P)) : derives G (included (head_aux P) (normal_table P) (Succ (head_aux_bound P))).
Proof.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (head_auxiliary_capacity G P HM)|apply successor_monotone;exact (head_original_capacity G P HM)|
 exact (ArithmeticModelCarrier.original_included G (head_original_bound P) (common_bound P) (head_original_table P) (common_table P)
 (head_original_capacity G P HM) (head_original G P HM) (common_original G P HM))|
 exact (head_normal G P HM)|exact (common_normal G P HM)].
Defined.
Definition offset_original G P (HM:derives G (conditions P)) : derives G (model (offset_original_bound P) (offset_original_table P) (Succ (offset_original_bound P))).
Proof. exact (ArithmeticWeakOffsetSetup.target_original G (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P)) (offset_weak_conditions G P HM)). Defined.
Definition offset_normal G P (HM:derives G (conditions P)) : derives G (ArithmeticNormalizedFacts.model (ArithmeticStandardOffsetSetup.out_aux_bound (offset_setup P)) (offset_original_table P) (Succ (offset_original_bound P)) (ArithmeticStandardOffsetSetup.out_aux (offset_setup P)) (Succ (ArithmeticStandardOffsetSetup.out_aux_bound (offset_setup P)))).
Proof. exact (ArithmeticWeakOffsetSetup.target_auxiliary G (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P)) (offset_weak_conditions G P HM)). Defined.
Definition offset_normal_included G P (HM:derives G (conditions P)) : derives G (included (ArithmeticStandardOffsetSetup.out_aux (offset_setup P)) (normal_table P) (Succ (ArithmeticStandardOffsetSetup.out_aux_bound (offset_setup P)))).
Proof.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (offset_auxiliary_capacity G P HM)|apply successor_monotone;exact (offset_original_capacity G P HM)|
 exact (ArithmeticModelCarrier.original_included G (offset_original_bound P) (common_bound P) (offset_original_table P) (common_table P)
 (offset_original_capacity G P HM) (offset_original G P HM) (common_original G P HM))|
 exact (offset_normal G P HM)|exact (common_normal G P HM)].
Defined.

Definition head_path_included G P (HM:derives G (conditions P)) : derives G (included (substitution_path_table P) (path_table P) (Succ (substitution_path_bound P))).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (head_path_capacity G P HM)|apply successor_monotone;exact (head_auxiliary_capacity G P HM)|exact (head_normal_included G P HM)|exact (substitution_path G P HM)|exact (target_path G P HM)]. Defined.
Definition offset_path_included G P (HM:derives G (conditions P)) : derives G (included (ArithmeticStandardOffsetSetup.new_path_table (offset_setup P)) (path_table P) (Succ (ArithmeticStandardOffsetSetup.new_path_bound (offset_setup P)))).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (offset_path_capacity G P HM)|apply successor_monotone;exact (offset_auxiliary_capacity G P HM)|exact (offset_normal_included G P HM)|
 exact (ArithmeticStandardOffsetSetup.target_path G (offset_setup P) (offset_conditions G P HM))|exact (target_path G P HM)]. Defined.
Definition head_export G P n t j u (HM:derives G (conditions P))
 (HF:derives G (ArithmeticHeadPathProgram.fact (substitution_path_bound P) (substitution_path_table P) n t j u)) :
 derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t j u).
Proof. eapply ArithmeticCountedModelCarrier.head;
 [exact (head_path_capacity G P HM)|exact (head_auxiliary_capacity G P HM)|exact (head_normal_included G P HM)|exact (substitution_path G P HM)|exact (target_path G P HM)|exact HF]. Defined.
Definition offset_standard_export G P n t j u (HM:derives G (conditions P))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardOffsetSetup.new_standard_bound (offset_setup P)) (ArithmeticStandardOffsetSetup.new_standard_table (offset_setup P)) n t j u)) :
 derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n t j u).
Proof. eapply ArithmeticCountedModelCarrier.standard;
 [exact (offset_standard_capacity G P HM)|exact (offset_path_capacity G P HM)|exact (offset_path_included G P HM)|
 exact (ArithmeticStandardOffsetSetup.target_standard G (offset_setup P) (offset_conditions G P HM))|exact (target_standard G P HM)|exact HF]. Defined.
Definition offset_syntax_model G P (HM:derives G (conditions P)) : derives G
 (model (ArithmeticStandardOffsetSetup.offset_bound (offset_setup P)) (ArithmeticStandardOffsetSetup.offset_syntax (offset_setup P)) (Succ (ArithmeticStandardOffsetSetup.offset_bound (offset_setup P)))).
Proof.
 exact (ArithmeticOffsetShiftCoherenceSetup.original_model G
 (ArithmeticOffsetSubstitutionSetup.coherence (ArithmeticWeakOffsetSetup.substitution_setup (ArithmeticStandardOffsetSetup.weak_setup (offset_setup P))))
 (ArithmeticOffsetSubstitutionSetup.coherence_conditions G _ (ArithmeticWeakOffsetSetup.substitution_conditions G _ (offset_weak_conditions G P HM)))).
Defined.
Definition offset_export G P k d t u (HM:derives G (conditions P))
 (HF:derives G (ArithmeticOffsetShiftProgram.fact (raw_offset_table P) (Succ (raw_offset_bound P)) k d t u)) :
 derives G (ArithmeticOffsetShiftProgram.fact (ArithmeticStandardOffsetSetup.offset_table (offset_setup P)) (Succ (ArithmeticStandardOffsetSetup.offset_bound (offset_setup P))) k d t u).
Proof. eapply ArithmeticCountedModelCarrier.offset;
 [exact (offset_capacity G P HM)|exact (raw_offset_original G P HM)|exact (offset_syntax_model G P HM)|exact (raw_offset_model G P HM)|
 exact (ArithmeticStandardOffsetCarrier.offset_model G (offset_setup P) (offset_conditions G P HM))|exact HF]. Defined.
Definition scope_export G P n t (HM:derives G (conditions P))
 (HF:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;t])) : derives G
 (fact (ArithmeticStandardOffsetSetup.scope_table (offset_setup P)) (Succ (ArithmeticStandardOffsetSetup.scope_bound (offset_setup P))) Scope [n;t]).
Proof. eapply ArithmeticModelCarrier.original_fact;
 [exact (offset_scope_capacity G P HM)|exact (raw_source_model G P HM)|exact (ArithmeticStandardOffsetCarrier.scope_model G (offset_setup P) (offset_conditions G P HM))|exact HF]. Defined.
Definition source_scope G P n t j u (HM:derives G (conditions P))
 (HF:derives G (ArithmeticStandardProgram.fact (old_standard_bound P) (old_standard_table P) n t j u))
 (HS:derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;u])) :
 derives G (fact (raw_source_table P) (Succ (raw_source_bound P)) Scope [n;t]).
Proof.
 exact (ArithmeticStandardScopes.source_scope G (old_standard_bound P) (old_standard_table P) (old_path_bound P) (old_path_table P)
 (src_bound P) (src_aux P) (src_bound P) (src_table P) (raw_source_bound P) (raw_source_table P) u n t j
 (ArithmeticHeadSubstitutionSetup.source_model G (head_setup P) (head_conditions G P HM)) (raw_source_model G P HM)
 (ArithmeticHeadSubstitutionSetup.source_normalized G (head_setup P) (head_conditions G P HM))
 (source_path G P HM) (source_standard G P HM) (weak_scope_capacity G P HM) (path_scope_capacity G P HM) HF HS).
Defined.

End ArithmeticCountedSubstitutionModels.
