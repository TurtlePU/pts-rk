(** Derive the enlarged counted setup and both actual beta prefixes from the original source models and the constructed forty-plus-seven model sequence. No head-application or inclusion premise is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticPositiveMonotonicity ArithmeticCountedModelBounds ArithmeticHeadApplicationParameters ArithmeticCountedModelSyntax ArithmeticCountedModelInstance ArithmeticCountedModelReady ArithmeticCountedSetupEnlargement ArithmeticStandardExtensionBounds ArithmeticStandardExtensionModels ArithmeticCountedSubstitutionSetup ArithmeticHeadApplicationSetup ArithmeticHeadApplication ArithmeticRelativeModelCarrier ArithmeticModelCarrier ArithmeticCountedModelCarrier ArithmeticNormalizedFacts ArithmeticNeutralTraceSetup ArithmeticHornModelSubstitution ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticStandardExtensionSetup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity ArithmeticStandardExtensionBounds.ArithmeticStandardExtensionBounds.

Definition instance B R N H S f g:=ArithmeticCountedSetupEnlargement.replace
 (ArithmeticCountedModelInstance.instance B R N H S f)
 (final_common B) (g 3) (final_normal B) (g 4) (final_path B) (g 5) (final_standard B) (g 6).
Definition application B f g:=application_parameters B (f 0) (f 23) (g 0) (g 1) (g 2).
Lemma instance_rename B R N H S f g r : ArithmeticCountedSubstitutionSetup.rename_parameters r (instance B R N H S f g)=instance (rename_term r B) (rename_term r R) (rename_term r N) (rename_term r H) (rename_term r S) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)).
Proof. unfold instance;rewrite ArithmeticCountedSetupEnlargement.replace_rename;unfold ArithmeticCountedSubstitutionSetup.rename_parameters;rewrite ArithmeticCountedModelInstance.instance_rename,final_common_rename,final_normal_rename,final_path_rename,final_standard_rename;reflexivity. Qed.
Lemma application_rename B f g r : ArithmeticHeadApplicationParameters.rename_parameters r (application B f g)=application (rename_term r B) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)).
Proof. unfold application;rewrite application_parameters_rename;reflexivity. Qed.
Lemma instance_subst B R N H S f g r : ArithmeticCountedSubstitutionSetup.subst_parameters r (instance B R N H S f g)=instance (subst_term r B) (subst_term r R) (subst_term r N) (subst_term r H) (subst_term r S) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)).
Proof. unfold instance;rewrite ArithmeticCountedSetupEnlargement.replace_subst;unfold ArithmeticCountedSubstitutionSetup.subst_parameters;rewrite ArithmeticCountedModelInstance.instance_subst,final_common_subst,final_normal_subst,final_path_subst,final_standard_subst;reflexivity. Qed.
Lemma application_subst B f g r : ArithmeticHeadApplicationParameters.subst_parameters r (application B f g)=application (subst_term r B) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)).
Proof. unfold application;rewrite application_parameters_subst;reflexivity. Qed.
Definition models B R N H S f g:=And (model B R (Succ B)) (And (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B)) (And (ArithmeticHeadPathProgram.model B N (Succ B) H) (And (ArithmeticStandardProgram.model B H (Succ B) S) (And (ArithmeticCountedModelSyntax.point B f) (ArithmeticStandardExtensionModels.point B f g))))).
Definition original G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (model B R (Succ B)).
Proof. eapply and_left;exact HM. Defined.
Definition normal G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticNormalizedFacts.model B R (Succ B) N (Succ B)).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition head G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticHeadPathProgram.model B N (Succ B) H).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition standard G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticStandardProgram.model B H (Succ B) S).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition counted G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticCountedModelSyntax.point B f).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition extension G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticStandardExtensionModels.point B f g).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma models_bounded B R N H S f g : bounded (models B R N H S f g).
Proof. unfold models;apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|];apply bounded_and;[apply ArithmeticNeutralTraceSetup.normalized_bounded|];apply bounded_and;[apply ArithmeticHeadPathProgram.model_bounded|];apply bounded_and;[apply ArithmeticStandardProgram.model_bounded|];apply bounded_and;[apply ArithmeticCountedModelSyntax.point_bounded|apply ArithmeticStandardExtensionModels.point_bounded]. Qed.
Lemma models_rename B R N H S f g r : rename_formula r (models B R N H S f g)=models (rename_term r B) (rename_term r R) (rename_term r N) (rename_term r H) (rename_term r S) (fun k=>rename_term r (f k)) (fun k=>rename_term r (g k)).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,ArithmeticHeadPathProgram.model_rename,ArithmeticStandardProgram.model_rename,ArithmeticCountedModelSyntax.point_rename,ArithmeticStandardExtensionModels.point_rename;reflexivity. Qed.
Lemma models_subst B R N H S f g r : subst_formula r (models B R N H S f g)=models (subst_term r B) (subst_term r R) (subst_term r N) (subst_term r H) (subst_term r S) (fun k=>subst_term r (f k)) (fun k=>subst_term r (g k)).
Proof. unfold models;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticNeutralTraceSetup.normalized_subst,ArithmeticHeadPathProgram.model_subst,ArithmeticStandardProgram.model_subst,ArithmeticCountedModelSyntax.point_subst,ArithmeticStandardExtensionModels.point_subst;reflexivity. Qed.
Definition counted_ready G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticCountedSubstitutionSetup.conditions (instance B R N H S f g)).
Proof.
 pose proof (counted G B R N H S f g HM) as HF;pose proof (extension G B R N H S f g HM) as HG.
 eapply ArithmeticCountedSetupEnlargement.ready.
 - exact (ArithmeticCountedModelReady.ready G B R N H S f (original G B R N H S f g HM) (normal G B R N H S f g HM) (head G B R N H S f g HM) (standard G B R N H S f g HM) HF).
 - exact (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) HG).
 - exact (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) HG).
 - apply common_old.
 - apply normal_old.
 - apply path_old.
 - apply standard_old.
 - apply path_limit.
 - apply standard_limit.
Defined.
Definition application_ready G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (ArithmeticHeadApplicationSetup.conditions (application B f g)).
Proof.
 pose proof (counted G B R N H S f g HM) as HF;pose proof (extension G B R N H S f g HM) as HG.
 unfold ArithmeticHeadApplicationSetup.conditions.
 apply and_intro;[exact (ArithmeticCountedModelSyntax.model_at G B f 23 ltac:(lia) HF)|].
 apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 0 ltac:(lia) HG)|].
 apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 1 ltac:(lia) HG)|].
 apply and_intro;[exact (ArithmeticStandardExtensionModels.model_at G B f g 2 ltac:(lia) HG)|].
 apply eq_reflexivity.
Defined.
Definition raw_normal_included G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (included N (f 23) (Succ B)).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (ArithmeticCountedModelBounds.raw_source G B)|apply successor_monotone;exact (ArithmeticCountedModelBounds.raw_source G B)| |exact (normal G B R N H S f g HM)|exact (ArithmeticCountedModelSyntax.model_at G B f 23 ltac:(lia) (counted G B R N H S f g HM))].
 exact (ArithmeticModelCarrier.original_included G B (ArithmeticCountedModelBounds.raw B) R (f 0) (ArithmeticCountedModelBounds.raw_source G B) (original G B R N H S f g HM) (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) (counted G B R N H S f g HM))).
Defined.
Definition raw_head G B R N H S f g n t j u (HM:derives G (models B R N H S f g))
 (HH:derives G (ArithmeticHeadPathProgram.fact B H n t j u)) : derives G (ArithmeticHeadPathProgram.fact B (g 0) n t j u).
Proof. eapply ArithmeticCountedModelCarrier.head;[apply reflexive|exact (ArithmeticCountedModelBounds.raw_source G B)|exact (raw_normal_included G B R N H S f g HM)|exact (head G B R N H S f g HM)|exact (ArithmeticStandardExtensionModels.model_at G B f g 0 ltac:(lia) (extension G B R N H S f g HM))|exact HH]. Defined.
Definition final_normal_included G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (included N (g 4) (Succ B)).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (source_normal G B)|apply successor_monotone;exact (source_common G B)| |exact (normal G B R N H S f g HM)|exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) (extension G B R N H S f g HM))].
 exact (ArithmeticModelCarrier.original_included G B (final_common B) R (g 3) (source_common G B) (original G B R N H S f g HM) (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) (extension G B R N H S f g HM))).
Defined.
Definition final_head G B R N H S f g n t j u (HM:derives G (models B R N H S f g))
 (HH:derives G (ArithmeticHeadPathProgram.fact B H n t j u)) : derives G (ArithmeticHeadPathProgram.fact (final_path B) (g 5) n t j u).
Proof. eapply ArithmeticCountedModelCarrier.head;[apply source_path|apply source_normal|exact (final_normal_included G B R N H S f g HM)|exact (head G B R N H S f g HM)|exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) (extension G B R N H S f g HM))|exact HH]. Defined.
Definition application_normal_included G B R N H S f g (HM:derives G (models B R N H S f g)) : derives G (included (g 1) (g 4) (Succ (application_limit B))).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [apply normal_application|apply successor_monotone;apply common_raw| |exact (ArithmeticStandardExtensionModels.model_at G B f g 1 ltac:(lia) (extension G B R N H S f g HM))|exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) (extension G B R N H S f g HM))].
 exact (ArithmeticModelCarrier.original_included G (ArithmeticCountedModelBounds.raw B) (final_common B) (f 0) (g 3) (common_raw G B) (ArithmeticCountedModelSyntax.model_at G B f 0 ltac:(lia) (counted G B R N H S f g HM)) (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) (extension G B R N H S f g HM))).
Defined.
Definition application_head G B R N H S f g n t j u x (HM:derives G (models B R N H S f g))
 (HH:derives G (ArithmeticHeadPathProgram.fact B H n t j u))
 (HX:derives G (fact (f 0) (Succ (ArithmeticCountedModelBounds.raw B)) Scope [n;x])) : derives G
 (ArithmeticHeadPathProgram.fact (final_path B) (g 5) n (binary TApp t x) j (binary TApp u x)).
Proof.
 pose proof (ArithmeticHeadApplication.construct G (application B f g) j n t u x (application_ready G B R N H S f g HM) (raw_head G B R N H S f g n t j u HM HH) HX) as HHX.
 eapply ArithmeticCountedModelCarrier.head;[apply path_application|apply normal_application|exact (application_normal_included G B R N H S f g HM)|exact (ArithmeticStandardExtensionModels.model_at G B f g 2 ltac:(lia) (extension G B R N H S f g HM))|exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) (extension G B R N H S f g HM))|exact HHX].
Defined.

End ArithmeticStandardExtensionSetup.
