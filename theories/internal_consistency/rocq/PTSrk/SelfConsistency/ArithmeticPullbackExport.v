(** Export the already constructed substitution/standardization outputs into one fixed larger setup. This avoids requiring monotonicity of the entire carrier telescope: its four output carriers are explicitly covered by the new seed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardBoundedPrefix ArithmeticCountedModelBounds ArithmeticCountedModelSyntax ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticStandardProgressSetup ArithmeticPullbackBounds ArithmeticStandardExtensionSetup ArithmeticStandardExtensionBounds ArithmeticStandardExtensionModels ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCountedModelCarrier ArithmeticAfterStepCarrier ArithmeticPositiveMonotonicity.
Module ArithmeticPullbackExport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity.
Definition common_bound G B C (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (Le (ArithmeticStandardExtensionBounds.final_common B) C).
Proof. eapply transitive;[apply ArithmeticPullbackBounds.common_seed|exact HB]. Defined.
Definition normal_bound G B C (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (Le (ArithmeticStandardExtensionBounds.final_normal B) C).
Proof. eapply transitive;[apply ArithmeticPullbackBounds.normal_seed|exact HB]. Defined.
Definition path_bound G B C (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (Le (ArithmeticStandardExtensionBounds.final_path B) C).
Proof. eapply transitive;[apply ArithmeticPullbackBounds.path_seed|exact HB]. Defined.
Definition standard_bound G B C (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (Le (ArithmeticStandardExtensionBounds.final_standard B) C).
Proof. eapply transitive;[apply ArithmeticPullbackBounds.standard_seed|exact HB]. Defined.
Definition normal_included G B R N H S f g C U V L E h k
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (included (g 4) V (Succ (ArithmeticStandardExtensionBounds.final_normal B))).
Proof.
 pose proof (ArithmeticStandardExtensionSetup.extension G B R N H S f g MB) as MG.
 eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (normal_bound G B C HB)|apply successor_monotone;exact (common_bound G B C HB)| |
 exact (ArithmeticStandardExtensionModels.model_at G B f g 4 ltac:(lia) MG)|exact (ArithmeticStandardExtensionSetup.normal G C U V L E h k MC)].
 exact (ArithmeticModelCarrier.original_included G (ArithmeticStandardExtensionBounds.final_common B) C (g 3) U (common_bound G B C HB)
 (ArithmeticStandardExtensionModels.model_at G B f g 3 ltac:(lia) MG) (ArithmeticStandardExtensionSetup.original G C U V L E h k MC)).
Defined.
Definition head_included G B R N H S f g C U V L E h k
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (included (g 5) L (Succ (ArithmeticStandardExtensionBounds.final_path B))).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (path_bound G B C HB)|apply successor_monotone;exact (normal_bound G B C HB)|exact (normal_included G B R N H S f g C U V L E h k MB MC HB)|
 exact (ArithmeticStandardExtensionModels.model_at G B f g 5 ltac:(lia) (ArithmeticStandardExtensionSetup.extension G B R N H S f g MB))|exact (ArithmeticStandardExtensionSetup.head G C U V L E h k MC)]. Defined.
Definition standard_source G B R N H S f g C U V L E h k n t j u
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard B) (g 6) n t j u)) : derives G (ArithmeticStandardProgram.fact C E n t j u).
Proof. eapply ArithmeticCountedModelCarrier.standard;
 [exact (standard_bound G B C HB)|exact (path_bound G B C HB)|exact (head_included G B R N H S f g C U V L E h k MB MC HB)|
 exact (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) (ArithmeticStandardExtensionSetup.extension G B R N H S f g MB))|exact (ArithmeticStandardExtensionSetup.standard G C U V L E h k MC)|exact HF]. Defined.
Definition standard G B R N H S f g C U V L E h k n t j u
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard B) (g 6) n t j u)) : derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard C) (k 6) n t j u).
Proof. exact (ArithmeticAfterStepCarrier.standard_export G C U V L E h k n t j u MC (standard_source G B R N H S f g C U V L E h k n t j u MB MC HB HF)). Defined.
Definition weak G B R N H S f g C U V L E h k n t d u
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticNormalizedFacts.fact (g 4) (Succ (ArithmeticStandardExtensionBounds.final_normal B)) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) : derives G (ArithmeticNormalizedFacts.fact V (Succ C) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]).
Proof.
 apply and_intro;[eapply transitive;[eapply and_left;exact HF|apply successor_monotone;exact (normal_bound G B C HB)]|].
 eapply use_included;[exact (normal_included G B R N H S f g C U V L E h k MB MC HB)|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition nodes_source_bound G C : derives G (Le C (ArithmeticCountedModelBounds.nodes C)).
Proof. eapply transitive;[apply ArithmeticCountedModelBounds.raw_source|exact (ArithmeticCallBounds.call_field G Context [ArithmeticCountedModelBounds.raw C;ArithmeticCountedModelBounds.raw C] 0)]. Defined.
Definition nodes_bound G B C (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (Le (ArithmeticCountedModelBounds.nodes B) (ArithmeticCountedModelBounds.nodes C)).
Proof. eapply transitive;[apply ArithmeticPullbackBounds.nodes_seed|eapply transitive;[exact HB|apply nodes_source_bound]]. Defined.
Definition nodes G B R N H S f g C U V L E h k t z
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes B) (f 22) t z)) : derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes C) (h 22) t z).
Proof. eapply ArithmeticCountedModelCarrier.relative_fact;
 [exact (nodes_bound G B C HB)|apply reflexive|apply ArithmeticStandardProgressSetup.included_identity|
 exact (ArithmeticCountedModelSyntax.model_at G B f 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G B R N H S f g MB))|
 exact (ArithmeticCountedModelSyntax.model_at G C h 22 ltac:(lia) (ArithmeticStandardExtensionSetup.counted G C U V L E h k MC))|exact HF]. Defined.
Definition result_export G A T C U n t v b
 (HC:derives G (Le A C)) (HI:derives G (included T U (Succ A)))
 (HF:derives G (ArithmeticStandardBoundedPrefix.result A T n t v b)) :
 derives G (ArithmeticStandardBoundedPrefix.result C U n t v b).
Proof.
 pose proof (renaming _ _ Datatypes.S HC) as PC.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite included_rename in PI;cbn [rename_term] in PI.
 unfold ArithmeticStandardBoundedPrefix.result in HF;eapply ex_elim;[exact HF|].
 unfold shift_formula;rewrite ArithmeticStandardBoundedPrefix.result_rename.
 eapply (ArithmeticStandardBoundedPrefix.introduce _ _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|].
 apply and_intro.
 - eapply transitive;[eapply and_left;eapply and_right;apply here|apply successor_monotone;apply under;exact PC].
 - eapply use_included;[apply under;exact PI|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition standard_included G B R N H S f g C U V L E h k
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C)) : derives G (included (g 6) E (Succ (ArithmeticStandardExtensionBounds.final_standard B))).
Proof. eapply ArithmeticRelativeModelCarrier.included_models;
 [exact (standard_bound G B C HB)|apply successor_monotone;exact (path_bound G B C HB)|exact (head_included G B R N H S f g C U V L E h k MB MC HB)|
 exact (ArithmeticStandardExtensionModels.model_at G B f g 6 ltac:(lia) (ArithmeticStandardExtensionSetup.extension G B R N H S f g MB))|exact (ArithmeticStandardExtensionSetup.standard G C U V L E h k MC)]. Defined.
Definition bounded_source G B R N H S f g C U V L E h k n t v b
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticStandardBoundedPrefix.result (ArithmeticStandardExtensionBounds.final_standard B) (g 6) n t v b)) : derives G (ArithmeticStandardBoundedPrefix.result C E n t v b).
Proof. exact (result_export G (ArithmeticStandardExtensionBounds.final_standard B) (g 6) C E n t v b (standard_bound G B C HB) (standard_included G B R N H S f g C U V L E h k MB MC HB) HF). Defined.
Definition bounded G B R N H S f g C U V L E h k n t v b
 (MB:derives G (ArithmeticStandardExtensionSetup.models B R N H S f g))
 (MC:derives G (ArithmeticStandardExtensionSetup.models C U V L E h k))
 (HB:derives G (Le (ArithmeticPullbackBounds.seed B) C))
 (HF:derives G (ArithmeticStandardBoundedPrefix.result (ArithmeticStandardExtensionBounds.final_standard B) (g 6) n t v b)) : derives G (ArithmeticStandardBoundedPrefix.result (ArithmeticStandardExtensionBounds.final_standard C) (k 6) n t v b).
Proof. eapply result_export;
 [apply ArithmeticAfterStepCarrier.standard_source_bound| |exact (bounded_source G B R N H S f g C U V L E h k n t v b MB MC HB HF)].
 eapply ArithmeticRelativeModelCarrier.included_models;
 [apply ArithmeticAfterStepCarrier.standard_source_bound|apply successor_monotone;apply ArithmeticStandardExtensionBounds.source_path|exact (ArithmeticAfterStepCarrier.final_head_included G C U V L E h k MC)|
 exact (ArithmeticStandardExtensionSetup.standard G C U V L E h k MC)|exact (ArithmeticStandardExtensionModels.model_at G C h k 6 ltac:(lia) (ArithmeticStandardExtensionSetup.extension G C U V L E h k MC))]. Defined.

End ArithmeticPullbackExport.
