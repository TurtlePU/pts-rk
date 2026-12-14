(** Actual source-model inclusion and fixed history-state bounds. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram.
From PTSrk.SelfConsistency Require Import ArithmeticStandardBranchPotential ArithmeticStandardBranchReserve ArithmeticUniformNormalCodeStep ArithmeticQuadraticEnvelope ArithmeticTermNodesProgram ArithmeticStrongInduction ArithmeticHeadRecoveryCapacity ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds.
From PTSrk.SelfConsistency Require Import ArithmeticFixedForwardBudget ArithmeticFixedForwardModels ArithmeticNormalNodeEnvelope ArithmeticForwardState ArithmeticNormalHistorySyntax.
From PTSrk.SelfConsistency Require Import ArithmeticAffineIterationEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticStandardRecoveryCapacity ArithmeticStandardBounds ArithmeticTermTowerBounds ArithmeticAffineIterationEnvelope ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryBudget ArithmeticNormalizedFacts ArithmeticNormalStepProgram ArithmeticStandardChainSyntax ArithmeticStandardBoundedPrefix ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticRawSubstitutionModelSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistorySyntax ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticNormalizedProgram ArithmeticNormalHistoryTraversal ArithmeticConstructedNormalStepInput ArithmeticDomainDeductions.
Module ArithmeticFixedHistoryModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Import ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds.

Import ArithmeticFixedHistoryBudget.ArithmeticFixedHistoryBudget ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Import ArithmeticFixedHistorySyntax.ArithmeticFixedHistorySyntax ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions.
Definition original_model G f (HC:derives G (conditions f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. eapply and_left;do 0 eapply and_right;eapply and_left;exact HC. Defined.
Definition normal_model G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalizedFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. eapply and_left;do 1 eapply and_right;eapply and_left;exact HC. Defined.
Definition step_model G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalStepProgram.model (f 4) (f 3) (Succ (f 2)) (f 5)).
Proof. eapply and_left;do 2 eapply and_right;eapply and_left;exact HC. Defined.
Definition main G f (HC:derives G (conditions f)) : derives G (ArithmeticStandardChainSyntax.common (carrier f) (f 7) (f 8) (f 9) (f 10)).
Proof. eapply and_left;do 3 eapply and_right;eapply and_left;exact HC. Defined.
Definition main_steps G f (HC:derives G (conditions f)) : derives G (ArithmeticNormalStepProgram.model (carrier f) (f 8) (Succ (carrier f)) (f 11)).
Proof. do 4 eapply and_right;eapply and_left;exact HC. Defined.
Definition source_scope G f (HC:derives G (conditions f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]).
Proof. eapply and_left;eapply and_right;exact HC. Defined.
Definition endpoint_digit G f (HC:derives G (conditions f)) : derives G (digitF (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) Zero (f 14)).
Proof. do 2 eapply and_right;exact HC. Defined.
Definition context_bound G f (HC:derives G (conditions f)) : derives G (Le (f 12) (f 0)).
Proof. apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 12;f 13] 0 (source_scope G f HC)). Defined.
Definition source_bound G f (HC:derives G (conditions f)) : derives G (Le (f 13) (f 0)).
Proof. apply reflects;exact (field_bound G (f 1) (Succ (f 0)) Scope [f 12;f 13] 1 (source_scope G f HC)). Defined.
Definition original_cover G f : derives G (Le (f 0) (carrier f)).
Proof. eapply transitive;[apply original_raw|apply raw_carrier]. Defined.
Definition normal_cover G f : derives G (Le (f 2) (carrier f)).
Proof. eapply transitive;[apply normal_raw|apply raw_carrier]. Defined.
Definition step_cover G f : derives G (Le (f 4) (carrier f)).
Proof. eapply transitive;[apply step_raw|apply raw_carrier]. Defined.
Definition context_fields G f (HC:derives G (conditions f)) : derives G (Le (f 12) (fields f)).
Proof. eapply transitive;[exact (context_bound G f HC)|eapply transitive;[apply original_raw|apply raw_fields]]. Defined.
Definition source_fields G f (HC:derives G (conditions f)) : derives G (Le (f 13) (fields f)).
Proof. eapply transitive;[exact (source_bound G f HC)|eapply transitive;[apply original_raw|apply raw_fields]]. Defined.
Definition main_scope G f (HC:derives G (conditions f)) : derives G (fact (f 7) (Succ (carrier f)) Scope [f 12;f 13]).
Proof. exact (ArithmeticModelCarrier.original_fact G (f 0) (carrier f) (f 1) (f 7) Scope [f 12;f 13] (original_cover G f) (original_model G f HC) (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 7) (f 8) (f 9) (f 10) (main G f HC)) (source_scope G f HC)). Defined.
Definition normal_included G f (HC:derives G (conditions f)) : derives G (ArithmeticPositiveMonotonicity.included (f 3) (f 8) (Succ (f 2))).
Proof. eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalizedProgram.program);
 [apply normal_cover|apply successor_monotone,original_cover| |exact (normal_model G f HC)|exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 7) (f 8) (f 9) (f 10) (main G f HC))].
 eapply ArithmeticModelCarrier.original_included;[apply original_cover|exact (original_model G f HC)|exact (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 7) (f 8) (f 9) (f 10) (main G f HC))]. Defined.
Definition step_fact G f u v (HC:derives G (conditions f))
 (HF:derives G (ArithmeticNormalStepProgram.fact (f 4) (f 5) ArithmeticNormalStepProgram.Step [f 12;u;v])) : derives G (ArithmeticNormalStepProgram.fact (carrier f) (f 11) ArithmeticNormalStepProgram.Step [f 12;u;v]).
Proof.
 assert (INC:derives G (ArithmeticPositiveMonotonicity.included (f 5) (f 11) (Succ (f 4)))).
 { eapply (ArithmeticRelativeModelCarrier.included_models _ ArithmeticNormalStepProgram.program);
   [apply step_cover|apply successor_monotone,normal_cover|exact (normal_included G f HC)|exact (step_model G f HC)|exact (main_steps G f HC)]. }
 apply and_intro.
 - eapply transitive;[eapply and_left;exact HF|apply successor_monotone,step_cover].
 - eapply ArithmeticPositiveMonotonicity.use_included;[exact INC|eapply and_left;exact HF|eapply and_right;exact HF].
Defined.
Definition step_source_bound G f u v (HF:derives G (ArithmeticNormalStepProgram.fact (f 4) (f 5) ArithmeticNormalStepProgram.Step [f 12;u;v])) : derives G (Le u (raw f)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (f 5) (Succ (f 4)) Context [f 12;u;v] 1 HF)|apply step_raw]. Defined.
Definition step_input G f j u v (HC:derives G (conditions f))
 (HF:derives G (ArithmeticNormalStepProgram.fact (f 4) (f 5) ArithmeticNormalStepProgram.Step [f 12;u;v]))
 (SC:derives G (fact (f 7) (Succ (carrier f)) Scope [f 12;u]))
 (HS:derives G (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) j u)) :
 derives G (ArithmeticConstructedNormalStepInput.inputs (carrier f) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) j u v).
Proof. pose proof (main G f HC) as MC;unfold ArithmeticConstructedNormalStepInput.inputs.
 apply and_intro;[exact (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.head G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
 apply and_intro;[exact (ArithmeticStandardChainSyntax.standard G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)|].
 apply and_intro;[exact (main_steps G f HC)|apply and_intro;[exact SC|apply and_intro;[exact (step_fact G f u v HC HF)|exact HS]]].
Defined.
Definition current_scope G f i p j u (HS:derives G (state f i p j u)) : derives G (fact (f 7) (Succ (carrier f)) Scope [f 12;u]).
Proof. eapply and_left;do 0 eapply and_right;exact HS. Defined.
Definition current_standard G f i p j u (HS:derives G (state f i p j u)) : derives G (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) j u).
Proof. eapply and_left;do 1 eapply and_right;exact HS. Defined.
Definition current_digit G f i p j u (HS:derives G (state f i p j u)) : derives G (digitF (f 15) (ArithmeticNormalHistorySyntax.width (f 4)) i u).
Proof. eapply and_left;do 2 eapply and_right;exact HS. Defined.
Definition current_rows G f i p j u (HS:derives G (state f i p j u)) : derives G (ArithmeticNormalHistorySyntax.rows (f 4) (f 5) (f 12) (f 15) i).
Proof. eapply and_left;do 3 eapply and_right;exact HS. Defined.
Definition clock_bound G f i p j u (HS:derives G (state f i p j u)) : derives G (Le (Add p i) (f 6)).
Proof. eapply and_left;do 4 eapply and_right;exact HS. Defined.
Definition work_bound G f i p j u (HS:derives G (state f i p j u)) : derives G (Le j (work f p)).
Proof. do 5 eapply and_right;exact HS. Defined.
Definition elapsed_bound G f i p j u (HS:derives G (state f i p j u)) : derives G (Le p (f 6)).
Proof. eapply transitive;[apply extend_right|exact (clock_bound G f i p j u HS)]. Defined.
Definition assignment_bounds G f i p j u (HS:derives G (state f i p j u)) : forall z,z<3->derives G (Le (values p j u z) (domain f)).
Proof. pose proof (elapsed_bound G f i p j u HS) as HP.
 intros [|[|[|z]]] Hz;try lia;cbn [values].
 - eapply transitive;[apply reflects;exact (field_bound G (f 10) (Succ (carrier f)) Context [f 12;f 13;j;u] 3 (current_standard G f i p j u HS))|apply carrier_domain].
 - exact (work_domain G f p j HP (work_bound G f i p j u HS)).
 - eapply transitive;[exact HP|apply count_domain].
Defined.
End ArithmeticFixedHistoryModels.
Print Assumptions ArithmeticFixedHistoryModels.step_fact.
Print Assumptions ArithmeticFixedHistoryModels.step_input.
