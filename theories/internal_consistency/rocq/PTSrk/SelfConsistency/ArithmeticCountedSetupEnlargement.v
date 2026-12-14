(** Enlarge the common output models of a counted-substitution setup while retaining the original source and every operational auxiliary. All twenty-eight conditions are derived from genuine new model certificates and explicit numerical capacities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedSubstitutionSetup ArithmeticNormalizedFacts ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds.
Module ArithmeticCountedSetupEnlargement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedSubstitutionSetup.ArithmeticCountedSubstitutionSetup.
Definition replace P C R N T V H W S:=CountedSubstitutionParameters (head_setup P) (offset_setup P) (old_path_bound P) (old_path_table P) (old_standard_bound P) (old_standard_table P) (nodes_bound P) (nodes_table P) (substitution_path_bound P) (substitution_path_table P) C R N T V H W S.
Lemma replace_rename P C R N T V H W S f : rename_parameters f (replace P C R N T V H W S)=replace (rename_parameters f P) (rename_term f C) (rename_term f R) (rename_term f N) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S).
Proof. destruct P;reflexivity. Qed.
Lemma replace_subst P C R N T V H W S f : subst_parameters f (replace P C R N T V H W S)=replace (subst_parameters f P) (subst_term f C) (subst_term f R) (subst_term f N) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S).
Proof. destruct P;reflexivity. Qed.
Definition ready G P C R N T V H W S
 (HP:derives G (conditions P))
 (MR:derives G (model C R (Succ C)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ C) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CC:derives G (Le (common_bound P) C))
 (CN:derives G (Le (normal_bound P) N))
 (CV:derives G (Le (path_bound P) V))
 (CW:derives G (Le (standard_bound P) W))
 (HV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (HW:derives G (Le (ArithmeticStandardBounds.limit N) W)) :
 derives G (conditions (replace P C R N T V H W S)).
Proof. unfold conditions.
 apply and_intro;[exact (head_conditions G P HP)|].
 apply and_intro;[exact (offset_conditions G P HP)|].
 apply and_intro;[exact (source_path G P HP)|].
 apply and_intro;[exact (source_standard G P HP)|].
 apply and_intro;[exact (node_model G P HP)|].
 apply and_intro;[exact (substitution_path G P HP)|].
 apply and_intro;[exact MR|].
 apply and_intro;[exact MT|].
 apply and_intro;[exact MH|].
 apply and_intro;[exact MS|].
 apply and_intro;[exact (head_capacity G P HP)|].
 apply and_intro;[exact (weak_scope_capacity G P HP)|].
 apply and_intro;[exact (path_scope_capacity G P HP)|].
 apply and_intro;[exact (source_scope_capacity G P HP)|].
 apply and_intro;[exact (offset_capacity G P HP)|].
 apply and_intro;[exact (offset_scope_capacity G P HP)|].
 apply and_intro;[exact (offset_depth_capacity G P HP)|].
 apply and_intro;[eapply transitive;[exact (head_original_capacity G P HP)|exact CC]|].
 apply and_intro;[eapply transitive;[exact (offset_original_capacity G P HP)|exact CC]|].
 apply and_intro;[eapply transitive;[exact (head_auxiliary_capacity G P HP)|exact CN]|].
 apply and_intro;[eapply transitive;[exact (offset_auxiliary_capacity G P HP)|exact CN]|].
 apply and_intro;[eapply transitive;[exact (head_path_capacity G P HP)|exact CV]|].
 apply and_intro;[eapply transitive;[exact (offset_path_capacity G P HP)|exact CV]|].
 apply and_intro;[eapply transitive;[exact (offset_standard_capacity G P HP)|exact CW]|].
 apply and_intro;[exact HV|].
 apply and_intro;[exact HW|].
 apply and_intro;[eapply transitive;[exact (field_capacity G P HP)|exact CN]|].
 apply and_intro;[exact (node_capacity G P HP)|].
 apply eq_reflexivity.
Defined.

End ArithmeticCountedSetupEnlargement.
