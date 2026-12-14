(** One acyclic collection of elementary carriers for counted substitution. Both transport routes share the original source, raw scope and actual offset models; only their completion and output models are separate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticScopeCarrier ArithmeticReadbackScopeBounds ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionInterchangeModelBounds ArithmeticWeakSubstitutionSetup ArithmeticStandardBounds ArithmeticTermNodesBounds ArithmeticInterchangeCarrier ArithmeticOffsetScopeOperations ArithmeticSubstitutionTransportCarrier ArithmeticWeakOffsetSetup ArithmeticStandardSubstitutionBudget.
Module ArithmeticCountedModelBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Lemma scope_offset_rename B f : rename_term f (ArithmeticOffsetScopeOperations.limit B)=ArithmeticOffsetScopeOperations.limit (rename_term f B).
Proof. apply ArithmeticOffsetScopeOperations.limit_rename. Qed.
Lemma scope_offset_subst B f : subst_term f (ArithmeticOffsetScopeOperations.limit B)=ArithmeticOffsetScopeOperations.limit (subst_term f B).
Proof. unfold ArithmeticOffsetScopeOperations.limit;rewrite invoke_subst;reflexivity. Qed.
Lemma interchange_subst B f : subst_term f (ArithmeticInterchangeCarrier.limit B)=ArithmeticInterchangeCarrier.limit (subst_term f B).
Proof. unfold ArithmeticInterchangeCarrier.limit;rewrite invoke_subst;reflexivity. Qed.
Definition raw B:=Add B (ArithmeticScopeCarrier.scope_limit B).
Lemma raw_rename B f : rename_term f (raw B)=raw (rename_term f B).
Proof. unfold raw;repeat progress (cbn [rename_term];rewrite ?ArithmeticScopeCarrier.scope_limit_rename);reflexivity. Qed.
Lemma raw_subst B f : subst_term f (raw B)=raw (subst_term f B).
Proof. unfold raw;repeat progress (cbn [subst_term];rewrite ?ArithmeticScopeCarrier.scope_limit_subst);reflexivity. Qed.
Definition offsets B:=ArithmeticRawSubstitutionModelSyntax.offsets (raw B).
Lemma offsets_rename B f : rename_term f (offsets B)=offsets (rename_term f B).
Proof. unfold offsets;repeat progress (cbn [rename_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.offsets_rename,?raw_rename);reflexivity. Qed.
Lemma offsets_subst B f : subst_term f (offsets B)=offsets (subst_term f B).
Proof. unfold offsets;repeat progress (cbn [subst_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.offsets_subst,?raw_subst);reflexivity. Qed.
Definition sub B:=ArithmeticRawSubstitutionModelSyntax.target (raw B).
Lemma sub_rename B f : rename_term f (sub B)=sub (rename_term f B).
Proof. unfold sub;repeat progress (cbn [rename_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename,?raw_rename);reflexivity. Qed.
Lemma sub_subst B f : subst_term f (sub B)=sub (subst_term f B).
Proof. unfold sub;repeat progress (cbn [subst_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.target_subst,?raw_subst);reflexivity. Qed.
Definition head_original B:=ArithmeticSubstitutionInterchangeModelBounds.output (sub B).
Lemma head_original_rename B f : rename_term f (head_original B)=head_original (rename_term f B).
Proof. unfold head_original;repeat progress (cbn [rename_term];rewrite ?ArithmeticSubstitutionInterchangeModelBounds.output_rename,?sub_rename);reflexivity. Qed.
Lemma head_original_subst B f : subst_term f (head_original B)=head_original (subst_term f B).
Proof. unfold head_original;repeat progress (cbn [subst_term];rewrite ?ArithmeticSubstitutionInterchangeModelBounds.output_subst,?sub_subst);reflexivity. Qed.
Definition head_aux B:=ArithmeticWeakSubstitutionSetup.auxiliary_limit (sub B).
Lemma head_aux_rename B f : rename_term f (head_aux B)=head_aux (rename_term f B).
Proof. unfold head_aux;repeat progress (cbn [rename_term];rewrite ?ArithmeticWeakSubstitutionSetup.auxiliary_limit_rename,?sub_rename);reflexivity. Qed.
Lemma head_aux_subst B f : subst_term f (head_aux B)=head_aux (subst_term f B).
Proof. unfold head_aux;repeat progress (cbn [subst_term];rewrite ?ArithmeticWeakSubstitutionSetup.auxiliary_limit_subst,?sub_subst);reflexivity. Qed.
Definition head_path B:=ArithmeticStandardBounds.limit (Succ (Add B (sub B))).
Lemma head_path_rename B f : rename_term f (head_path B)=head_path (rename_term f B).
Proof. unfold head_path;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardBounds.limit_rename,?sub_rename);reflexivity. Qed.
Lemma head_path_subst B f : subst_term f (head_path B)=head_path (subst_term f B).
Proof. unfold head_path;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardBounds.limit_subst,?sub_subst);reflexivity. Qed.
Definition nodes B:=ArithmeticTermNodesBounds.limit (raw B).
Lemma nodes_rename B f : rename_term f (nodes B)=nodes (rename_term f B).
Proof. unfold nodes;repeat progress (cbn [rename_term];rewrite ?ArithmeticTermNodesBounds.limit_rename,?raw_rename);reflexivity. Qed.
Lemma nodes_subst B f : subst_term f (nodes B)=nodes (subst_term f B).
Proof. unfold nodes;repeat progress (cbn [subst_term];rewrite ?ArithmeticTermNodesBounds.limit_subst,?raw_subst);reflexivity. Qed.
Definition completion B:=Add (ArithmeticInterchangeCarrier.limit (offsets B)) (ArithmeticOffsetScopeOperations.limit (offsets B)).
Lemma completion_rename B f : rename_term f (completion B)=completion (rename_term f B).
Proof. unfold completion;repeat progress (cbn [rename_term];rewrite ?ArithmeticInterchangeCarrier.limit_rename,?scope_offset_rename,?offsets_rename);reflexivity. Qed.
Lemma completion_subst B f : subst_term f (completion B)=completion (subst_term f B).
Proof. unfold completion;repeat progress (cbn [subst_term];rewrite ?interchange_subst,?scope_offset_subst,?offsets_subst);reflexivity. Qed.
Definition compact B:=ArithmeticRawSubstitutionModelSyntax.target (completion B).
Lemma compact_rename B f : rename_term f (compact B)=compact (rename_term f B).
Proof. unfold compact;repeat progress (cbn [rename_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.target_rename,?completion_rename);reflexivity. Qed.
Lemma compact_subst B f : subst_term f (compact B)=compact (subst_term f B).
Proof. unfold compact;repeat progress (cbn [subst_term];rewrite ?ArithmeticRawSubstitutionModelSyntax.target_subst,?completion_subst);reflexivity. Qed.
Definition offset_scopes B:=ArithmeticScopeCarrier.scope_limit (compact B).
Lemma offset_scopes_rename B f : rename_term f (offset_scopes B)=offset_scopes (rename_term f B).
Proof. unfold offset_scopes;repeat progress (cbn [rename_term];rewrite ?ArithmeticScopeCarrier.scope_limit_rename,?compact_rename);reflexivity. Qed.
Lemma offset_scopes_subst B f : subst_term f (offset_scopes B)=offset_scopes (subst_term f B).
Proof. unfold offset_scopes;repeat progress (cbn [subst_term];rewrite ?ArithmeticScopeCarrier.scope_limit_subst,?compact_subst);reflexivity. Qed.
Definition offset_shifts B:=ArithmeticShiftEnvelopes.limit (offset_scopes B).
Lemma offset_shifts_rename B f : rename_term f (offset_shifts B)=offset_shifts (rename_term f B).
Proof. unfold offset_shifts;repeat progress (cbn [rename_term];rewrite ?ArithmeticShiftEnvelopes.limit_rename,?offset_scopes_rename);reflexivity. Qed.
Lemma offset_shifts_subst B f : subst_term f (offset_shifts B)=offset_shifts (subst_term f B).
Proof. unfold offset_shifts;repeat progress (cbn [subst_term];rewrite ?ArithmeticShiftEnvelopes.limit_subst,?offset_scopes_subst);reflexivity. Qed.
Definition offset_original B:=ArithmeticSubstitutionTransportCarrier.limit (offset_shifts B).
Lemma offset_original_rename B f : rename_term f (offset_original B)=offset_original (rename_term f B).
Proof. unfold offset_original;repeat progress (cbn [rename_term];rewrite ?ArithmeticSubstitutionTransportCarrier.limit_rename,?offset_shifts_rename);reflexivity. Qed.
Lemma offset_original_subst B f : subst_term f (offset_original B)=offset_original (subst_term f B).
Proof. unfold offset_original;repeat progress (cbn [subst_term];rewrite ?ArithmeticSubstitutionTransportCarrier.limit_subst,?offset_shifts_subst);reflexivity. Qed.
Definition offset_aux B:=ArithmeticWeakOffsetSetup.auxiliary_limit (raw B) (offsets B).
Lemma offset_aux_rename B f : rename_term f (offset_aux B)=offset_aux (rename_term f B).
Proof. unfold offset_aux;repeat progress (cbn [rename_term];rewrite ?ArithmeticWeakOffsetSetup.auxiliary_limit_rename,?raw_rename,?offsets_rename);reflexivity. Qed.
Lemma offset_aux_subst B f : subst_term f (offset_aux B)=offset_aux (subst_term f B).
Proof. unfold offset_aux;repeat progress (cbn [subst_term];rewrite ?ArithmeticWeakOffsetSetup.auxiliary_limit_subst,?raw_subst,?offsets_subst);reflexivity. Qed.
Definition offset_path B:=ArithmeticStandardBounds.limit (Succ (Add B (offsets B))).
Lemma offset_path_rename B f : rename_term f (offset_path B)=offset_path (rename_term f B).
Proof. unfold offset_path;repeat progress (cbn [rename_term];rewrite ?ArithmeticStandardBounds.limit_rename,?offsets_rename);reflexivity. Qed.
Lemma offset_path_subst B f : subst_term f (offset_path B)=offset_path (subst_term f B).
Proof. unfold offset_path;repeat progress (cbn [subst_term];rewrite ?ArithmeticStandardBounds.limit_subst,?offsets_subst);reflexivity. Qed.
Definition common B:=Add (head_original B) (offset_original B).
Lemma common_rename B f : rename_term f (common B)=common (rename_term f B).
Proof. unfold common;repeat progress (cbn [rename_term];rewrite ?head_original_rename,?offset_original_rename);reflexivity. Qed.
Lemma common_subst B f : subst_term f (common B)=common (subst_term f B).
Proof. unfold common;repeat progress (cbn [subst_term];rewrite ?head_original_subst,?offset_original_subst);reflexivity. Qed.
Definition fields B:=Add (sub B) (Add B (ArithmeticStandardSubstitutionBudget.charge B (nodes B) B)).
Lemma fields_rename B f : rename_term f (fields B)=fields (rename_term f B).
Proof. unfold fields;repeat progress (cbn [rename_term];rewrite ?sub_rename,?ArithmeticStandardSubstitutionBudget.charge_rename,?nodes_rename);reflexivity. Qed.
Lemma fields_subst B f : subst_term f (fields B)=fields (subst_term f B).
Proof. unfold fields;repeat progress (cbn [subst_term];rewrite ?sub_subst,?ArithmeticStandardSubstitutionBudget.charge_subst,?nodes_subst);reflexivity. Qed.
Definition normal B:=Add (head_aux B) (Add (offset_aux B) (fields B)).
Lemma normal_rename B f : rename_term f (normal B)=normal (rename_term f B).
Proof. unfold normal;repeat progress (cbn [rename_term];rewrite ?head_aux_rename,?offset_aux_rename,?fields_rename);reflexivity. Qed.
Lemma normal_subst B f : subst_term f (normal B)=normal (subst_term f B).
Proof. unfold normal;repeat progress (cbn [subst_term];rewrite ?head_aux_subst,?offset_aux_subst,?fields_subst);reflexivity. Qed.
Definition path B:=Add (head_path B) (Add (offset_path B) (ArithmeticStandardBounds.limit (normal B))).
Lemma path_rename B f : rename_term f (path B)=path (rename_term f B).
Proof. unfold path;repeat progress (cbn [rename_term];rewrite ?head_path_rename,?offset_path_rename,?ArithmeticStandardBounds.limit_rename,?normal_rename);reflexivity. Qed.
Lemma path_subst B f : subst_term f (path B)=path (subst_term f B).
Proof. unfold path;repeat progress (cbn [subst_term];rewrite ?head_path_subst,?offset_path_subst,?ArithmeticStandardBounds.limit_subst,?normal_subst);reflexivity. Qed.
Definition standard B:=Add (offset_path B) (ArithmeticStandardBounds.limit (normal B)).
Lemma standard_rename B f : rename_term f (standard B)=standard (rename_term f B).
Proof. unfold standard;repeat progress (cbn [rename_term];rewrite ?offset_path_rename,?ArithmeticStandardBounds.limit_rename,?normal_rename);reflexivity. Qed.
Lemma standard_subst B f : subst_term f (standard B)=standard (subst_term f B).
Proof. unfold standard;repeat progress (cbn [subst_term];rewrite ?offset_path_subst,?ArithmeticStandardBounds.limit_subst,?normal_subst);reflexivity. Qed.

Definition raw_source G B : derives G (Le B (raw B)).
Proof. apply extend_right. Defined.
Definition raw_scope G B : derives G (Le (ArithmeticScopeCarrier.scope_limit B) (raw B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition raw_weak_scope G B : derives G (Le (ArithmeticReadbackScopeBounds.limit B B) (raw B)).
Proof. apply reflexive. Defined.
Definition raw_path_scope G B : derives G (Le (ArithmeticReadbackScopeBounds.limit Zero B) (raw B)).
Proof. apply ArithmeticAdditionOrder.monotone;[apply ArithmeticOrderDeductions.zero|apply reflexive]. Defined.
Definition completion_shift G B : derives G (Le (ArithmeticInterchangeCarrier.limit (offsets B)) (completion B)).
Proof. apply extend_right. Defined.
Definition completion_scope G B : derives G (Le (ArithmeticOffsetScopeOperations.limit (offsets B)) (completion B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition common_head G B : derives G (Le (head_original B) (common B)).
Proof. apply extend_right. Defined.
Definition common_offset G B : derives G (Le (offset_original B) (common B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.
Definition normal_head G B : derives G (Le (head_aux B) (normal B)).
Proof. apply extend_right. Defined.
Definition normal_offset G B : derives G (Le (offset_aux B) (normal B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition normal_fields G B : derives G (Le (fields B) (normal B)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition path_head G B : derives G (Le (head_path B) (path B)).
Proof. apply extend_right. Defined.
Definition path_offset G B : derives G (Le (offset_path B) (path B)).
Proof. eapply transitive;[apply extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition path_limit G B : derives G (Le (ArithmeticStandardBounds.limit (normal B)) (path B)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition standard_offset G B : derives G (Le (offset_path B) (standard B)).
Proof. apply extend_right. Defined.
Definition standard_limit G B : derives G (Le (ArithmeticStandardBounds.limit (normal B)) (standard B)).
Proof. apply ArithmeticDigitBounds.extend_left. Defined.

End ArithmeticCountedModelBounds.
