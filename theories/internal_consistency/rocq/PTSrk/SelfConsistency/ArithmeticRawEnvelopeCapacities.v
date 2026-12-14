(** Triangular elementary capacities for all six literal helper models.
    Raw data are bounded first, then syntax, counts and entry lists. These
    deductions establish the numeric premises of the envelope theorem. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram ArithmeticTermNodesBounds
 ArithmeticTermNodesViews ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticBinaryConstructors ArithmeticPairDeductions ArithmeticCallCongruence ArithmeticStructuralCallBounds ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.
From PTSrk.SelfConsistency Require Import ArithmeticDigitBounds ArithmeticAdditionCancellation.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticDomainDeductions ArithmeticHornProofs ArithmeticStrongInduction ArithmeticCheckerInversion ArithmeticHornCases ArithmeticClauseArguments ArithmeticScopeConstructors ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticHornInstanceSyntax ArithmeticClauseInvariant ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram ArithmeticBoundedTermNodes.
From PTSrk.SelfConsistency Require Import ArithmeticRawReplacementProgram ArithmeticEnvironmentNodes.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSetup.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticScopedNodeWitness.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeBudget ArithmeticRawExponentBudget
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentShiftView ArithmeticEnvironmentShiftValues ArithmeticSharedEnvironmentAgreement.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax ArithmeticNumeralDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopedEnvironmentListSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup ArithmeticReplacementCodeSyntax ArithmeticReplacementCodeEnvelope
 ArithmeticInitialEnvironmentNodesSyntax ArithmeticScopedEnvironmentList ArithmeticHornModelSubstitution ArithmeticIteratedEnvironmentModelActions ArithmeticFiniteSetActions ArithmeticMultiplicationOrder ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawReplacement.
Module ArithmeticRawEnvelopeCapacities.



Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Import ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation.
Import StructuralCodes ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticHornProofs.ArithmeticHornProofs ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticShiftNodesSyntax.ArithmeticShiftNodesSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticFactTransport.ArithmeticFactTransport ArithmeticHornInstanceSyntax.ArithmeticHornInstanceSyntax ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction.ArithmeticRelativeHornConstruction ArithmeticEnvironmentNodesProgram.ArithmeticEnvironmentNodesProgram.

Import ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup.

Import ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Import ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.

Import ArithmeticEnvironmentCodeSyntax.ArithmeticEnvironmentCodeSyntax.
Import ArithmeticScopedEnvironmentListSyntax.ArithmeticScopedEnvironmentListSyntax.

Definition input_limit K L C:=Add (Exp C) (Add K L).
Definition raw_limit K L C:=Add (ArithmeticReplacementCodeSetup.scope_head K L C) (ArithmeticUniformRawReplacement.size (input_limit K L C)).
Definition syntax_limit B K L C:=Add (invoke Scope [raw_limit K L C;raw_limit K L C]) (ArithmeticNumericEnvelopes.head_limit (Add K (Succ B))).
Definition node_limit B K L C:=Add
 (ArithmeticTermNodesProgram.query (Add (syntax_limit B K L C) (raw_limit K L C)) (Succ B))
 (ArithmeticTermNodesBounds.limit (syntax_limit B K L C)).
Definition list_limit B K L C:=ArithmeticEnvironmentNodesProgram.query (Succ B) (raw_limit K L C).
Definition total B K L C:=Add (syntax_limit B K L C) (Add (raw_limit K L C) (Add (node_limit B K L C) (list_limit B K L C))).
Definition storage B K L C:=ArithmeticFiniteSetActions.capacity (Succ (total B K L C)).
Definition instance B K L C R T H A:=EnvironmentNodeParameters (syntax_limit B K L C) R (raw_limit K L C) T
 (node_limit B K L C) H (list_limit B K L C) A (Succ B).
Lemma input_limit_rename K L C f : rename_term f (input_limit K L C)=input_limit (rename_term f K) (rename_term f L) (rename_term f C).
Proof. reflexivity. Qed.
Lemma input_limit_subst K L C f : subst_term f (input_limit K L C)=input_limit (subst_term f K) (subst_term f L) (subst_term f C).
Proof. reflexivity. Qed.
Lemma raw_limit_rename K L C f : rename_term f (raw_limit K L C)=raw_limit (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold raw_limit;cbn [rename_term];rewrite ArithmeticUniformRawReplacement.size_rename,input_limit_rename;reflexivity. Qed.
Lemma raw_limit_subst K L C f : subst_term f (raw_limit K L C)=raw_limit (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold raw_limit;cbn [subst_term];rewrite ArithmeticUniformRawReplacement.size_subst,input_limit_subst;reflexivity. Qed.
Lemma syntax_limit_rename B K L C f : rename_term f (syntax_limit B K L C)=syntax_limit (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold syntax_limit;cbn [rename_term];rewrite invoke_rename,ArithmeticNumericEnvelopes.head_limit_rename;cbn [map rename_term];rewrite !raw_limit_rename;reflexivity. Qed.
Lemma syntax_limit_subst B K L C f : subst_term f (syntax_limit B K L C)=syntax_limit (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold syntax_limit;cbn [subst_term];rewrite invoke_subst,ArithmeticNumericEnvelopes.head_limit_subst;cbn [map subst_term];rewrite !raw_limit_subst;reflexivity. Qed.
Lemma node_limit_rename B K L C f : rename_term f (node_limit B K L C)=node_limit (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold node_limit,ArithmeticTermNodesProgram.query;cbn [rename_term];rewrite invoke_rename,ArithmeticTermNodesBounds.limit_rename;cbn [map rename_term];rewrite !syntax_limit_rename,raw_limit_rename;reflexivity. Qed.
Lemma node_limit_subst B K L C f : subst_term f (node_limit B K L C)=node_limit (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold node_limit,ArithmeticTermNodesProgram.query;cbn [subst_term];rewrite invoke_subst,ArithmeticTermNodesBounds.limit_subst;cbn [map subst_term];rewrite !syntax_limit_subst,raw_limit_subst;reflexivity. Qed.
Lemma list_limit_rename B K L C f : rename_term f (list_limit B K L C)=list_limit (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold list_limit;rewrite ArithmeticEnvironmentNodesProgram.query_rename,raw_limit_rename;reflexivity. Qed.
Lemma list_limit_subst B K L C f : subst_term f (list_limit B K L C)=list_limit (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold list_limit;rewrite ArithmeticEnvironmentNodesProgram.query_subst,raw_limit_subst;reflexivity. Qed.
Lemma total_rename B K L C f : rename_term f (total B K L C)=total (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold total;cbn [rename_term];rewrite syntax_limit_rename,raw_limit_rename,node_limit_rename,list_limit_rename;reflexivity. Qed.
Lemma total_subst B K L C f : subst_term f (total B K L C)=total (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold total;cbn [subst_term];rewrite syntax_limit_subst,raw_limit_subst,node_limit_subst,list_limit_subst;reflexivity. Qed.
Lemma storage_rename B K L C f : rename_term f (storage B K L C)=storage (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite total_rename;reflexivity. Qed.
Lemma storage_subst B K L C f : subst_term f (storage B K L C)=storage (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [subst_term];rewrite total_subst;reflexivity. Qed.
Lemma instance_rename B K L C R T H A f : rename_parameters f (instance B K L C R T H A)=instance (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f T) (rename_term f H) (rename_term f A).
Proof. unfold instance,rename_parameters,map_parameters;cbn [syntax_bound syntax_table raw_bound raw_table node_bound node_table list_bound list_table entry_bound];rewrite syntax_limit_rename,raw_limit_rename,node_limit_rename,list_limit_rename;reflexivity. Qed.
Lemma instance_subst B K L C R T H A f : subst_parameters f (instance B K L C R T H A)=instance (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f R) (subst_term f T) (subst_term f H) (subst_term f A).
Proof. unfold instance,subst_parameters,map_parameters;cbn [syntax_bound syntax_table raw_bound raw_table node_bound node_table list_bound list_table entry_bound];rewrite syntax_limit_subst,raw_limit_subst,node_limit_subst,list_limit_subst;reflexivity. Qed.
Definition models B K L C R T U H A Q:=And (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))) (And (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))) (And (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))) (And (ArithmeticTermNodesProgram.model (node_limit B K L C) H) (And (ArithmeticEnvironmentNodesProgram.model (list_limit B K L C) (node_limit B K L C) H A) (ArithmeticEnvironmentInvariantProgram.model Scope (raw_limit K L C) R (Succ (syntax_limit B K L C)) Q (Succ (raw_limit K L C))))))).
Definition syntax_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticCheckerFacts.model (syntax_limit B K L C) R (Succ (syntax_limit B K L C))).
Proof. eapply and_left;exact HM. Defined.
Definition environment_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticHereditaryFacts.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) T (Succ (raw_limit K L C))).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition raw_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticRawReplacementProgram.model (raw_limit K L C) R (Succ (syntax_limit B K L C)) U (Succ (raw_limit K L C))).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition node_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticTermNodesProgram.model (node_limit B K L C) H).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition entries_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticEnvironmentNodesProgram.model (list_limit B K L C) (node_limit B K L C) H A).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition scoped_model G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G (ArithmeticEnvironmentInvariantProgram.model Scope (raw_limit K L C) R (Succ (syntax_limit B K L C)) Q (Succ (raw_limit K L C))).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Lemma models_rename B K L C R T U H A Q f : rename_formula f (models B K L C R T U H A Q)=models (rename_term f B) (rename_term f K) (rename_term f L) (rename_term f C) (rename_term f R) (rename_term f T) (rename_term f U) (rename_term f H) (rename_term f A) (rename_term f Q).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticRawReplacementProgram.model_rename,ArithmeticTermNodesProgram.model_rename,ArithmeticEnvironmentNodesProgram.model_rename,ArithmeticEnvironmentInvariantProgram.model_rename;cbn [rename_term];rewrite !syntax_limit_rename,!raw_limit_rename,!node_limit_rename,!list_limit_rename;reflexivity. Qed.
Lemma models_subst B K L C R T U H A Q f : subst_formula f (models B K L C R T U H A Q)=models (subst_term f B) (subst_term f K) (subst_term f L) (subst_term f C) (subst_term f R) (subst_term f T) (subst_term f U) (subst_term f H) (subst_term f A) (subst_term f Q).
Proof. unfold models;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticIteratedEnvironmentModelActions.hereditary_subst,ArithmeticRawReplacementProgram.model_subst,ArithmeticTermNodesProgram.model_subst,ArithmeticEnvironmentNodesProgram.model_subst,ArithmeticEnvironmentInvariantProgram.model_subst;cbn [subst_term];rewrite !syntax_limit_subst,!raw_limit_subst,!node_limit_subst,!list_limit_subst;reflexivity. Qed.
Definition ready G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G
 (ArithmeticReplacementCodeSetup.models (instance B K L C R T H A) U K L C).
Proof.
 apply and_intro.
 - apply and_intro;[exact (syntax_model G B K L C R T U H A Q HM)|].
   apply and_intro;[exact (raw_model G B K L C R T U H A Q HM)|].
   apply and_intro;[exact (node_model G B K L C R T U H A Q HM)|].
   apply and_intro;[exact (entries_model G B K L C R T U H A Q HM)|].
   apply and_intro;[apply reflexive|].
   apply and_intro;[apply extend_right|apply successor_monotone,zero].
 - apply and_intro;[exact (environment_model G B K L C R T U H A Q HM)|].
   apply and_intro;[apply extend_left|].
   apply and_intro;[apply extend_right|apply extend_right].
Defined.
Definition initial_ready G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G
 (ArithmeticInitialEnvironmentNodesSyntax.models (ArithmeticReplacementCodeSetup.worker (instance B K L C R T H A) Q)).
Proof.
 apply and_intro;[exact (syntax_model G B K L C R T U H A Q HM)|].
 apply and_intro;[exact (node_model G B K L C R T U H A Q HM)|].
 apply and_intro;[exact (scoped_model G B K L C R T U H A Q HM)|].
 apply and_intro;[exact (entries_model G B K L C R T U H A Q HM)|].
 apply and_intro;[apply extend_left|apply reflexive].
Defined.
Definition initialize G B K L C R T U H A Q n l E (HM:derives G (models B K L C R T U H A Q))
 (HS:derives G (scoped (instance B K L C R T H A) n l E)) (HB:derives G (Le E B)) :
 derives G (listed (instance B K L C R T H A) E).
Proof.
 eapply ArithmeticScopedEnvironmentList.initialize.
 - apply and_intro;[exact (environment_model G B K L C R T U H A Q HM)|exact (scoped_model G B K L C R T U H A Q HM)].
 - exact (initial_ready G B K L C R T U H A Q HM).
 - exact HS.
 - apply successor_right;exact HB.
Defined.
Definition envelope_law B K L C R T U H A:=All (ArithmeticReplacementCodeSyntax.property (instance B K L C R T H A) U K L C).
Definition laws G B K L C R T U H A Q (HM:derives G (models B K L C R T U H A Q)) : derives G
 (envelope_law B K L C R T U H A).
Proof. apply ArithmeticReplacementCodeEnvelope.all_envelopes;exact (ready G B K L C R T U H A Q HM). Defined.
Definition syntax_storage G B K L C : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (syntax_limit B K L C))) (storage B K L C)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone.
 apply extend_right. Defined.
Definition raw_storage G B K L C : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (raw_limit K L C))) (storage B K L C)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone.
 eapply transitive;[apply extend_right|apply extend_left]. Defined.
Definition node_storage G B K L C : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (node_limit B K L C))) (storage B K L C)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone.
 eapply transitive;[apply extend_right|eapply transitive;apply extend_left]. Defined.
Definition list_storage G B K L C : derives G (Le (ArithmeticFiniteSetActions.capacity (Succ (list_limit B K L C))) (storage B K L C)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,successor_monotone.
 eapply transitive;[apply extend_left|eapply transitive;apply extend_left]. Defined.
End ArithmeticRawEnvelopeCapacities.
Print Assumptions ArithmeticRawEnvelopeCapacities.ready.
Print Assumptions ArithmeticRawEnvelopeCapacities.initial_ready.
Print Assumptions ArithmeticRawEnvelopeCapacities.initialize.
Print Assumptions ArithmeticRawEnvelopeCapacities.laws.
