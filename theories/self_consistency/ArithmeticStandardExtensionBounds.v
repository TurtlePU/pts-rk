(** Fixed elementary carriers for standard beta extension. Seven extra models cover head application, original substitution scopes, literal beta descriptors and final counted paths. Loose maxima bound storage only; the theorem retains the actual structural charge. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticCountedModelBounds ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds ArithmeticStandardBounds ArithmeticScopeCarrier ArithmeticStandardExtensionBudget ArithmeticStandardSubstitutionBudget ArithmeticBetaPrefix ArithmeticNormalizedProgram.
Module ArithmeticStandardExtensionBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCountedModelBounds.ArithmeticCountedModelBounds.

Definition application_parameters B R N H T K:=ArithmeticHeadApplicationParameters.HeadApplicationParameters (raw B) N R (raw B) B H T K.
Definition application_limit B:=ArithmeticHeadApplicationBounds.limit (application_parameters B Zero Zero Zero Zero Zero).
Lemma application_limit_exact B R N H T K : ArithmeticHeadApplicationBounds.limit (application_parameters B R N H T K)=application_limit B.
Proof. reflexivity. Qed.
Lemma application_parameters_rename B R N H T K f : ArithmeticHeadApplicationParameters.rename_parameters f (application_parameters B R N H T K)=application_parameters (rename_term f B) (rename_term f R) (rename_term f N) (rename_term f H) (rename_term f T) (rename_term f K).
Proof. unfold application_parameters,ArithmeticHeadApplicationParameters.rename_parameters,ArithmeticHeadApplicationParameters.map_parameters;cbn [ArithmeticHeadApplicationParameters.source_bound ArithmeticHeadApplicationParameters.source_table ArithmeticHeadApplicationParameters.base_table ArithmeticHeadApplicationParameters.base_bound ArithmeticHeadApplicationParameters.path_bound ArithmeticHeadApplicationParameters.path_table ArithmeticHeadApplicationParameters.target_normal_table ArithmeticHeadApplicationParameters.target_path_table];rewrite raw_rename;reflexivity. Qed.
Lemma application_parameters_subst B R N H T K f : ArithmeticHeadApplicationParameters.subst_parameters f (application_parameters B R N H T K)=application_parameters (subst_term f B) (subst_term f R) (subst_term f N) (subst_term f H) (subst_term f T) (subst_term f K).
Proof. unfold application_parameters,ArithmeticHeadApplicationParameters.subst_parameters,ArithmeticHeadApplicationParameters.map_parameters;cbn [ArithmeticHeadApplicationParameters.source_bound ArithmeticHeadApplicationParameters.source_table ArithmeticHeadApplicationParameters.base_table ArithmeticHeadApplicationParameters.base_bound ArithmeticHeadApplicationParameters.path_bound ArithmeticHeadApplicationParameters.path_table ArithmeticHeadApplicationParameters.target_normal_table ArithmeticHeadApplicationParameters.target_path_table];rewrite raw_subst;reflexivity. Qed.
Lemma application_limit_rename B f : rename_term f (application_limit B)=application_limit (rename_term f B).
Proof. unfold application_limit;rewrite ArithmeticHeadApplicationBounds.limit_rename,application_parameters_rename;reflexivity. Qed.
Lemma application_limit_subst B f : subst_term f (application_limit B)=application_limit (subst_term f B).
Proof. unfold application_limit;rewrite ArithmeticHeadApplicationBounds.limit_subst,application_parameters_subst;reflexivity. Qed.
Definition source_fields B:=Add B (sub B).
Definition maximum_charge B:=ArithmeticStandardExtensionBudget.beta_charge B B B B (nodes B).
Definition fields B:=Add (ArithmeticBetaPrefix.redex (source_fields B) (source_fields B) (source_fields B))
 (Add ArithmeticBetaPrefix.marker (Add (source_fields B) (maximum_charge B))).
Definition shape_queries:=Add (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort])
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]).
Definition final_common B:=Add (common B) (Add (raw B) (ArithmeticScopeCarrier.scope_limit (sub B))).
Definition final_normal B:=Add (normal B) (Add (application_limit B) (Add shape_queries (ArithmeticStandardBounds.limit (fields B)))).
Definition final_path B:=Add (path B) (Add (application_limit B) (ArithmeticStandardBounds.limit (final_normal B))).
Definition final_standard B:=Add (standard B) (ArithmeticStandardBounds.limit (final_normal B)).
Lemma source_fields_rename B f : rename_term f (source_fields B)=source_fields (rename_term f B).
Proof. unfold source_fields;cbn [rename_term];rewrite sub_rename;reflexivity. Qed.
Lemma maximum_charge_rename B f : rename_term f (maximum_charge B)=maximum_charge (rename_term f B).
Proof. unfold maximum_charge,ArithmeticStandardExtensionBudget.beta_charge,ArithmeticStandardSubstitutionBudget.charge;cbn [rename_term];rewrite nodes_rename;reflexivity. Qed.
Lemma fields_rename B f : rename_term f (fields B)=fields (rename_term f B).
Proof. unfold fields;cbn [rename_term];rewrite ArithmeticBetaPrefix.redex_rename,ArithmeticBetaPrefix.marker_rename,!source_fields_rename,maximum_charge_rename;reflexivity. Qed.
Lemma shape_queries_rename f : rename_term f shape_queries=shape_queries.
Proof. reflexivity. Qed.
Lemma final_common_rename B f : rename_term f (final_common B)=final_common (rename_term f B).
Proof. unfold final_common;repeat progress (cbn [rename_term];rewrite ?common_rename,?raw_rename,?ArithmeticScopeCarrier.scope_limit_rename,?sub_rename);reflexivity. Qed.
Lemma final_normal_rename B f : rename_term f (final_normal B)=final_normal (rename_term f B).
Proof. unfold final_normal;repeat progress (cbn [rename_term];rewrite ?normal_rename,?application_limit_rename,?shape_queries_rename,?ArithmeticStandardBounds.limit_rename,?fields_rename);reflexivity. Qed.
Lemma final_path_rename B f : rename_term f (final_path B)=final_path (rename_term f B).
Proof. unfold final_path;repeat progress (cbn [rename_term];rewrite ?path_rename,?application_limit_rename,?ArithmeticStandardBounds.limit_rename,?final_normal_rename);reflexivity. Qed.
Lemma final_standard_rename B f : rename_term f (final_standard B)=final_standard (rename_term f B).
Proof. unfold final_standard;repeat progress (cbn [rename_term];rewrite ?standard_rename,?ArithmeticStandardBounds.limit_rename,?final_normal_rename);reflexivity. Qed.
Lemma source_fields_subst B f : subst_term f (source_fields B)=source_fields (subst_term f B).
Proof. unfold source_fields;cbn [subst_term];rewrite sub_subst;reflexivity. Qed.
Lemma maximum_charge_subst B f : subst_term f (maximum_charge B)=maximum_charge (subst_term f B).
Proof. unfold maximum_charge,ArithmeticStandardExtensionBudget.beta_charge,ArithmeticStandardSubstitutionBudget.charge;cbn [subst_term];rewrite nodes_subst;reflexivity. Qed.
Lemma fields_subst B f : subst_term f (fields B)=fields (subst_term f B).
Proof. unfold fields;cbn [subst_term];rewrite ArithmeticBetaPrefix.redex_subst,ArithmeticBetaPrefix.marker_subst,!source_fields_subst,maximum_charge_subst;reflexivity. Qed.
Lemma shape_queries_subst f : subst_term f shape_queries=shape_queries.
Proof. reflexivity. Qed.
Lemma final_common_subst B f : subst_term f (final_common B)=final_common (subst_term f B).
Proof. unfold final_common;repeat progress (cbn [subst_term];rewrite ?common_subst,?raw_subst,?ArithmeticScopeCarrier.scope_limit_subst,?sub_subst);reflexivity. Qed.
Lemma final_normal_subst B f : subst_term f (final_normal B)=final_normal (subst_term f B).
Proof. unfold final_normal;repeat progress (cbn [subst_term];rewrite ?normal_subst,?application_limit_subst,?shape_queries_subst,?ArithmeticStandardBounds.limit_subst,?fields_subst);reflexivity. Qed.
Lemma final_path_subst B f : subst_term f (final_path B)=final_path (subst_term f B).
Proof. unfold final_path;repeat progress (cbn [subst_term];rewrite ?path_subst,?application_limit_subst,?ArithmeticStandardBounds.limit_subst,?final_normal_subst);reflexivity. Qed.
Lemma final_standard_subst B f : subst_term f (final_standard B)=final_standard (subst_term f B).
Proof. unfold final_standard;repeat progress (cbn [subst_term];rewrite ?standard_subst,?ArithmeticStandardBounds.limit_subst,?final_normal_subst);reflexivity. Qed.

Definition common_old G B : derives G (Le (common B) (final_common B)).
Proof. apply extend_right. Defined.
Definition common_raw G B : derives G (Le (raw B) (final_common B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition common_scopes G B : derives G (Le (ArithmeticScopeCarrier.scope_limit (sub B)) (final_common B)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition normal_old G B : derives G (Le (normal B) (final_normal B)).
Proof. apply extend_right. Defined.
Definition normal_application G B : derives G (Le (application_limit B) (final_normal B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition normal_shapes G B : derives G (Le shape_queries (final_normal B)).
Proof. eapply transitive;[apply extend_right|do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive]. Defined.
Definition normal_queries G B : derives G (Le (ArithmeticStandardBounds.limit (fields B)) (final_normal B)).
Proof. do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive. Defined.
Definition normal_fields G B : derives G (Le (fields B) (final_normal B)).
Proof. exact (ArithmeticStandardBounds.source_cover G _ _ (normal_queries G B)). Defined.
Definition path_old G B : derives G (Le (path B) (final_path B)).
Proof. apply extend_right. Defined.
Definition path_application G B : derives G (Le (application_limit B) (final_path B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition path_limit G B : derives G (Le (ArithmeticStandardBounds.limit (final_normal B)) (final_path B)).
Proof. eapply transitive;apply ArithmeticDigitBounds.extend_left. Defined.
Definition standard_old G B : derives G (Le (standard B) (final_standard B)).
Proof. apply extend_right. Defined.
Definition standard_limit G B : derives G (Le (ArithmeticStandardBounds.limit (final_normal B)) (final_standard B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition field_redex G B : derives G (Le (ArithmeticBetaPrefix.redex (source_fields B) (source_fields B) (source_fields B)) (fields B)).
Proof. apply extend_right. Defined.
Definition field_marker G B : derives G (Le ArithmeticBetaPrefix.marker (fields B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition field_base G B : derives G (Le (source_fields B) (fields B)).
Proof. eapply transitive;[apply extend_right|do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive]. Defined.
Definition field_charge G B : derives G (Le (maximum_charge B) (fields B)).
Proof. do 3 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive. Defined.
Definition field_source G B : derives G (Le B (fields B)).
Proof. eapply transitive;[apply extend_right|apply field_base]. Defined.
Definition field_substitution G B : derives G (Le (sub B) (fields B)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply field_base]. Defined.
Definition source_common G B : derives G (Le B (final_common B)).
Proof. eapply transitive;[apply raw_source|apply common_raw]. Defined.
Definition source_normal G B : derives G (Le B (final_normal B)).
Proof. eapply transitive;[apply field_source|apply normal_fields]. Defined.
Definition source_path G B : derives G (Le B (final_path B)).
Proof. eapply transitive;[apply source_normal|apply ArithmeticStandardBounds.source_cover,path_limit]. Defined.
Definition atomic_shape_bound G B : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.AShape [atom TSort]) (final_normal B)).
Proof. eapply transitive;[apply extend_right|apply normal_shapes]. Defined.
Definition normal_shape_bound G B : derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.NShape [ArithmeticBetaPrefix.filler]) (final_normal B)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply normal_shapes]. Defined.

End ArithmeticStandardExtensionBounds.
