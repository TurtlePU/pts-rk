(** One fixed capacity setup for replacement envelopes. Models use the
    original relations. The reserve bounds all newly derived scope heads. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeBudget ArithmeticEnvironmentCodeEnvelope
 ArithmeticEnvironmentMapScopeSyntax ArithmeticEnvironmentMapScope ArithmeticEnvironmentNodesPreservation ArithmeticEnvironmentLookupReconstruction ArithmeticReplacementNodesSyntax.
Module ArithmeticReplacementCodeSetup.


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

Definition worker P U:=EnvironmentNodeParameters (syntax_bound P) (syntax_table P) (raw_bound P) U
 (node_bound P) (node_table P) (list_bound P) (list_table P) (entry_bound P).
Lemma worker_rename P U f : rename_parameters f (worker P U)=worker (rename_parameters f P) (rename_term f U).
Proof. reflexivity. Qed.
Lemma worker_subst P U f : subst_parameters f (worker P U)=worker (subst_parameters f P) (subst_term f U).
Proof. reflexivity. Qed.
Definition cost P K L:=ArithmeticReplacementCodeBudget.lift_cost (entry_bound P) (Add K (entry_bound P)) L.
Definition result P K L e s u:=envelope (ArithmeticReplacementCodeBudget.budget (cost P K L) e s) u.
Definition scope_head K L C:=ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [K;L;Exp C].
Definition models P U K L C:=And (conditions (worker P U))
 (And (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)))
 (And (Le (ArithmeticNumericEnvelopes.head_limit (Add K (entry_bound P))) (syntax_bound P))
 (And (Le (invoke Scope [raw_bound P;raw_bound P]) (syntax_bound P)) (Le (scope_head K L C) (raw_bound P))))).
Lemma cost_rename P K L f : rename_term f (cost P K L)=cost (rename_parameters f P) (rename_term f K) (rename_term f L).
Proof. reflexivity. Qed.
Lemma cost_subst P K L f : subst_term f (cost P K L)=cost (subst_parameters f P) (subst_term f K) (subst_term f L).
Proof. reflexivity. Qed.
Lemma result_rename P K L e s u f : rename_formula f (result P K L e s u)=result (rename_parameters f P) (rename_term f K) (rename_term f L) (rename_term f e) (rename_term f s) (rename_term f u).
Proof. reflexivity. Qed.
Lemma result_subst P K L e s u f : subst_formula f (result P K L e s u)=result (subst_parameters f P) (subst_term f K) (subst_term f L) (subst_term f e) (subst_term f s) (subst_term f u).
Proof. reflexivity. Qed.
Lemma scope_head_rename K L C f : rename_term f (scope_head K L C)=scope_head (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold scope_head,ArithmeticHereditaryProgram.query;rewrite invoke_rename;reflexivity. Qed.
Lemma models_rename P U K L C f : rename_formula f (models P U K L C)=models (rename_parameters f P) (rename_term f U) (rename_term f K) (rename_term f L) (rename_term f C).
Proof. unfold models;cbn [rename_formula];rewrite conditions_rename,worker_rename,ArithmeticHereditaryFacts.model_rename,ArithmeticNumericEnvelopes.head_limit_rename,invoke_rename,scope_head_rename;reflexivity. Qed.
Definition worker_models G P U K L C (HM:derives G (models P U K L C)) : derives G (conditions (worker P U)).
Proof. eapply and_left;exact HM. Defined.
Definition environment_model G P U K L C (HM:derives G (models P U K L C)) : derives G (ArithmeticHereditaryFacts.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))).
Proof. eapply and_left;eapply and_right;exact HM. Defined.
Definition numeral_capacity G P U K L C (HM:derives G (models P U K L C)) : derives G (Le (ArithmeticNumericEnvelopes.head_limit (Add K (entry_bound P))) (syntax_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;exact HM. Defined.
Definition syntax_capacity G P U K L C (HM:derives G (models P U K L C)) : derives G (Le (invoke Scope [raw_bound P;raw_bound P]) (syntax_bound P)).
Proof. eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition scope_capacity G P U K L C (HM:derives G (models P U K L C)) : derives G (Le (scope_head K L C) (raw_bound P)).
Proof. eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HM. Defined.
Definition envelope_models G P U K L C (HM:derives G (models P U K L C)) : derives G (ArithmeticEnvironmentCodeSyntax.models P (Add K (entry_bound P))).
Proof.
 pose proof (worker_models G P U K L C HM) as HW.
 apply and_intro;[exact (syntax_model G (worker P U) HW)|].
 apply and_intro;[exact (node_model G (worker P U) HW)|].
 apply and_intro;[exact (environment_model G P U K L C HM)|].
 apply and_intro;[exact (list_model G (worker P U) HW)|exact (numeral_capacity G P U K L C HM)].
Defined.
Definition scope_models G P U K L C (HM:derives G (models P U K L C)) : derives G (ArithmeticEnvironmentMapScopeSyntax.models P).
Proof. apply and_intro;[exact (syntax_model G (worker P U) (worker_models G P U K L C HM))|].
 apply and_intro;[exact (environment_model G P U K L C HM)|exact (syntax_capacity G P U K L C HM)]. Defined.
Definition result_equal G P K L e s t u v (HS:derives G (Eq s t)) (HU:derives G (Eq u v))
 (HR:derives G (result P K L e s u)) : derives G (result P K L e t v).
Proof.
 pose proof (eq_subst G s t (result (rename_parameters Datatypes.S P) (shift_term K) (shift_term L) (shift_term e) (Var 0) (shift_term u))) as H0.
 unfold inst in H0;rewrite !result_subst,!parameters_inst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
 pose proof (H0 HS HR) as H1.
 eapply left_equality;[apply addition_left;exact HU|exact H1].
Defined.
Definition environment_lookup G P U K L C E i u e (HM:derives G (models P U K L C))
 (HG:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Get [E;i;u]))
 (HE:derives G (envelope e E)) : derives G (envelope e u).
Proof.
 eapply ArithmeticRawExponentBudget.code_smaller;[|exact HE].
 apply forget_successor.
 eapply ArithmeticEnvironmentLookupReconstruction.value_bound;[exact (environment_model G P U K L C HM)|].
 exact (ArithmeticSharedEnvironmentAgreement.get_preserved G false true (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (raw_table P) E i u
 (raw_model G (worker P U) (worker_models G P U K L C HM)) (environment_model G P U K L C HM) HG).
Defined.
Definition scope_bound G P U K L C n l F (HM:derives G (models P U K L C))
 (HN:derives G (Le (Succ n) K)) (HL:derives G (Le l L)) (HF:derives G (Le F (Exp C))) :
 derives G (Le (ArithmeticEnvironmentMapScopeSyntax.head n l F) (raw_bound P)).
Proof.
 eapply transitive;[|exact (scope_capacity G P U K L C HM)].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HN|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HL|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact HF|apply reflexive].
Defined.
End ArithmeticReplacementCodeSetup.
Print Assumptions ArithmeticReplacementCodeSetup.environment_lookup.
Print Assumptions ArithmeticReplacementCodeSetup.scope_bound.
