(** Retain the genuine step count and recover Standard in one fixed carrier. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryModels ArithmeticConstructedNormalStep ArithmeticConstructedContractSyntax ArithmeticStandardExtensionBounds ArithmeticCountedModelBounds ArithmeticTermNodesCodeBound ArithmeticModelTelescope ArithmeticStandardExtensionBudget ArithmeticProductComparison ArithmeticForwardWorkEnvelope.
Module ArithmeticFixedHistoryStep.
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
Import ArithmeticFixedHistoryModels.ArithmeticFixedHistoryModels ArithmeticDomainDeductions.ArithmeticDomainDeductions.
Definition from_path G f p v R N H S d (HC:derives G (conditions f))
 (HP:derives G (Le (Succ p) (f 6)))
 (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common (carrier f)) (ArithmeticStandardExtensionBounds.final_normal (carrier f)) (ArithmeticStandardExtensionBounds.final_path (carrier f)) (ArithmeticStandardExtensionBounds.final_standard (carrier f)) R N H S))
 (HD:derives G (Le d (work f (Succ p))))
 (HF:derives G (ArithmeticStandardProgram.fact (ArithmeticStandardExtensionBounds.final_standard (carrier f)) S (f 12) (f 13) d v)) : derives G (output f (Succ p) v).
Proof.
 pose proof (main G f HC) as MA.
 assert (SC:derives G (fact R (Succ (ArithmeticStandardExtensionBounds.final_common (carrier f))) Scope [f 12;f 13])).
 { eapply ArithmeticModelCarrier.original_fact;
   [eapply transitive;[apply original_cover|apply ArithmeticStandardExtensionBounds.source_common]|exact (original_model G f HC)|exact (ArithmeticStandardChainSyntax.original G _ _ _ _ R N H S HM)|exact (source_scope G f HC)]. }
 pose proof (ArithmeticStandardRecoveryCapacity.recover G (ArithmeticStandardExtensionBounds.final_common (carrier f)) R (ArithmeticStandardExtensionBounds.final_normal (carrier f)) N (ArithmeticStandardExtensionBounds.final_path (carrier f)) H (ArithmeticStandardExtensionBounds.final_standard (carrier f)) S (carrier f) (f 7) (f 8) (f 9) (f 10) (f 12) (f 13) d v
 (ArithmeticStandardChainSyntax.original G _ _ _ _ R N H S HM)
 (ArithmeticStandardChainSyntax.normal G _ _ _ _ R N H S HM)
 (ArithmeticStandardChainSyntax.head G _ _ _ _ R N H S HM)
 (ArithmeticStandardChainSyntax.standard G _ _ _ _ R N H S HM) SC HF
 (ArithmeticStandardChainSyntax.original G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MA)
 (ArithmeticStandardChainSyntax.normal G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MA)
 (ArithmeticStandardChainSyntax.head G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MA)
 (ArithmeticStandardChainSyntax.standard G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MA)
 (standard_cover G f (f 12) (f 13) d (context_fields G f HC) (source_fields G f HC) (work_fields G f (Succ p) d HP HD))) as REC.
 apply and_intro;[eapply and_left;eapply and_right;exact REC|].
 eapply ArithmeticStandardBoundedPrefix.introduce;[exact HD|do 2 eapply and_right;exact REC].
Defined.
Definition with_prefix G f p v R N H S (HC:derives G (conditions f))
 (HP:derives G (Le (Succ p) (f 6)))
 (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common (carrier f)) (ArithmeticStandardExtensionBounds.final_normal (carrier f)) (ArithmeticStandardExtensionBounds.final_path (carrier f)) (ArithmeticStandardExtensionBounds.final_standard (carrier f)) R N H S))
 (HR:derives G (ArithmeticStandardBoundedPrefix.result (ArithmeticStandardExtensionBounds.final_standard (carrier f)) S (f 12) (f 13) v (work f (Succ p)))) : derives G (output f (Succ p) v).
Proof.
 pose proof (renaming _ _ Datatypes.S HC) as PC;rewrite conditions_rename in PC.
 pose proof (renaming _ _ Datatypes.S HP) as PP;cbn [rename_formula rename_term] in PP.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite ArithmeticStandardChainSyntax.chain_rename,!ArithmeticStandardExtensionBounds.final_common_rename,!ArithmeticStandardExtensionBounds.final_normal_rename,!ArithmeticStandardExtensionBounds.final_path_rename,!ArithmeticStandardExtensionBounds.final_standard_rename,!carrier_rename in PM.
 unfold ArithmeticStandardBoundedPrefix.result in HR;eapply ex_elim;[exact HR|];unfold shift_formula;rewrite output_rename;cbn [rename_term].
 eapply (from_path _ (fun z=>shift_term (f z)) (shift_term p) (shift_term v) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (Var 0));[relax PC|relax PP|relax PM| |].
 - match goal with |-derives ?C _=>change (derives C (Le (Var 0) (shift_term (work f (Succ p))))) end;eapply and_left;apply here.
 - unfold shift_term;rewrite <-carrier_rename,<-ArithmeticStandardExtensionBounds.final_standard_rename;eapply and_right;apply here.
Defined.
Definition from_point G f p j u v R N H S T z (HC:derives G (conditions f))
 (HP:derives G (Le (Succ p) (f 6)))
 (HU:derives G (Le u (raw f))) (HJ:derives G (Le j (work f p)))
 (HT:derives G (ArithmeticConstructedContractSyntax.point (carrier f) (f 12) (f 13) j u v R N H S T z)) : derives G (output f (Succ p) v).
Proof.
 assert (HM:derives G (ArithmeticStandardChainSyntax.chain (ArithmeticStandardExtensionBounds.final_common (carrier f)) (ArithmeticStandardExtensionBounds.final_normal (carrier f)) (ArithmeticStandardExtensionBounds.final_path (carrier f)) (ArithmeticStandardExtensionBounds.final_standard (carrier f)) R N H S)).
 { unfold ArithmeticStandardChainSyntax.chain.
   apply and_intro;[eapply and_left;exact HT|].
   apply and_intro;[eapply and_left;eapply and_right;exact HT|].
   apply and_intro;[eapply and_left;do 2 eapply and_right;exact HT|eapply and_left;do 3 eapply and_right;exact HT]. }
 assert (MN:derives G (ArithmeticTermNodesProgram.model (ArithmeticCountedModelBounds.nodes (carrier f)) T)) by (eapply and_left;do 4 eapply and_right;exact HT).
 assert (FN:derives G (ArithmeticTermNodesProgram.fact (ArithmeticCountedModelBounds.nodes (carrier f)) T u z)) by (eapply and_left;do 5 eapply and_right;exact HT).
 pose proof (ArithmeticTermNodesCodeBound.bound G (ArithmeticCountedModelBounds.nodes (carrier f)) T u z MN FN) as ZU.
 assert (BW:derives G (Le (ArithmeticStandardExtensionBudget.one_step z j) (work f (Succ p)))).
 { eapply ArithmeticForwardWorkEnvelope.advance;[exact HU|exact HJ|].
   apply successor_monotone,ArithmeticProductComparison.monotone;[exact ZU|apply reflexive]. }
 eapply (with_prefix G f p v R N H S HC HP HM).
 eapply ArithmeticStandardBoundedPrefix.enlarge;[exact BW|do 6 eapply and_right;exact HT].
Defined.
Definition construct G f p j u v (HC:derives G (conditions f))
 (HP:derives G (Le (Succ p) (f 6))) (HJ:derives G (Le j (work f p)))
 (SC:derives G (fact (f 7) (Succ (carrier f)) Scope [f 12;u]))
 (HS:derives G (ArithmeticStandardProgram.fact (carrier f) (f 10) (f 12) (f 13) j u))
 (HF:derives G (ArithmeticNormalStepProgram.fact (f 4) (f 5) ArithmeticNormalStepProgram.Step [f 12;u;v])) : derives G (output f (Succ p) v).
Proof.
 pose proof (step_source_bound G f u v HF) as HU.
 pose proof (ArithmeticConstructedNormalStep.transport G (carrier f) (f 7) (f 8) (f 9) (f 10) (f 11) (f 12) (f 13) j u v (step_input G f j u v HC HF SC HS)) as EX.
 pose proof (push 6 (ArithmeticConstructedContractSyntax.storage (carrier f)) G _ HC) as PC;unfold raise in PC;rewrite conditions_rename in PC.
 pose proof (push 6 (ArithmeticConstructedContractSyntax.storage (carrier f)) G _ HP) as PP;unfold raise in PP;cbn [rename_formula rename_term] in PP.
 pose proof (push 6 (ArithmeticConstructedContractSyntax.storage (carrier f)) G _ HJ) as PJ;unfold raise in PJ;cbn [rename_formula] in PJ;rewrite work_rename in PJ.
 pose proof (push 6 (ArithmeticConstructedContractSyntax.storage (carrier f)) G _ HU) as PU;unfold raise in PU;cbn [rename_formula] in PU;rewrite raw_rename in PU.
 unfold ArithmeticConstructedContractSyntax.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite output_rename;cbn [rename_term].
 eapply (from_point _ (fun z=>up 6 (f z)) (up 6 p) (up 6 j) (up 6 u) (up 6 v) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [relax PC|relax PP|relax PU|relax PJ|].
 unfold up;rewrite <-carrier_rename;apply here.
Defined.
End ArithmeticFixedHistoryStep.
Print Assumptions ArithmeticFixedHistoryStep.construct.
