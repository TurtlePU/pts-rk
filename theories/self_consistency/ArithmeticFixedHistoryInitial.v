(** Initialize the fixed history fold from original Scope and the literal history. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryStep ArithmeticFixedForwardInvariant ArithmeticFactTransport.
From PTSrk.SelfConsistency Require Import ArithmeticFixedHistoryFold ArithmeticStandardIdentity.
Module ArithmeticFixedHistoryInitial.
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
Definition ready G f (HM:derives G (models f))
 (SC:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]))
 (HH:derives G (ArithmeticNormalHistorySyntax.point (f 4) (f 5) (f 12) (f 13) (f 14) (f 6) (f 16) (f 15))) : derives G (conditions f).
Proof. apply and_intro;[exact HM|apply and_intro;[exact SC|]].
 exact (ArithmeticNormalHistorySyntax.initial G (f 4) (f 5) (f 12) (f 13) (f 14) (f 16) (f 15) (and_right _ _ _ HH)). Defined.
Definition initialize G f (HC:derives G (conditions f))
 (HH:derives G (ArithmeticNormalHistorySyntax.point (f 4) (f 5) (f 12) (f 13) (f 14) (f 6) (f 16) (f 15))) : derives G (state f (f 16) Zero Zero (f 13)).
Proof. pose proof (main G f HC) as MC;pose proof (and_right _ _ _ HH) as HP.
 unfold state;apply and_intro;[exact (main_scope G f HC)|apply and_intro].
 - exact (ArithmeticStandardIdentity.identity G (f 0) (f 1) (carrier f) (f 8) (Succ (carrier f)) (f 9) (carrier f) (f 10) (f 12) (f 13)
   (original_model G f HC) (ArithmeticStandardChainSyntax.head G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC)
   (ArithmeticStandardChainSyntax.standard G _ _ _ _ (f 7) (f 8) (f 9) (f 10) MC) (identity_cover G f) (identity_cover G f) (source_scope G f HC)).
 - apply and_intro;[exact (ArithmeticNormalHistorySyntax.last G (f 4) (f 5) (f 12) (f 13) (f 14) (f 16) (f 15) HP)|].
   apply and_intro;[exact (ArithmeticNormalHistorySyntax.trace_rows G (f 4) (f 5) (f 12) (f 13) (f 14) (f 16) (f 15) HP)|].
   apply and_intro;[eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|eapply and_left;exact HH]|apply ArithmeticOrderDeductions.zero].
Defined.
Definition from_point G f (HM:derives G (models f))
 (SC:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]))
 (HH:derives G (ArithmeticNormalHistorySyntax.point (f 4) (f 5) (f 12) (f 13) (f 14) (f 6) (f 16) (f 15))) : derives G (result f).
Proof. pose proof (ready G f HM SC HH) as HC.
 exact (ArithmeticFixedHistoryFold.run G f (f 16) Zero Zero (f 13) HC (initialize G f HC HH)). Defined.
Definition parameters (f:nat->term) l L z:=match z with 15=>L|16=>l|_=>f z end.
Definition from_history G f (HM:derives G (models f))
 (SC:derives G (fact (f 1) (Succ (f 0)) Scope [f 12;f 13]))
 (HH:derives G (ArithmeticNormalHistorySyntax.result (f 4) (f 5) (f 12) (f 13) (f 14) (f 6))) : derives G (result f).
Proof.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (ArithmeticNormalHistorySyntax.storage (f 4)) G _ SC) as PS;unfold raise in PS;rewrite fact_rename in PS;cbn [rename_term map] in PS.
 unfold ArithmeticNormalHistorySyntax.result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH];unfold raise;rewrite result_rename.
 eapply (from_point _ (parameters (fun z=>up 2 (f z)) (Var 1) (Var 0)));[relax PM|relax PS|apply here].
Defined.
Definition inputs (f:nat->term):=And (models f) (And (fact (f 1) (Succ (f 0)) Scope [f 12;f 13])
 (ArithmeticNormalHistorySyntax.result (f 4) (f 5) (f 12) (f 13) (f 14) (f 6))).
Definition construct G f (HI:derives G (inputs f)) : derives G (result f).
Proof. eapply (from_history G f);[eapply and_left;exact HI|eapply and_left;eapply and_right;exact HI|do 2 eapply and_right;exact HI]. Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 15 (Imp (inputs (fun z=>Var (14-z))) (result (fun z=>Var (14-z)))).
Definition closed : derives [] sentence.
Proof. unfold sentence;do 15 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticFixedHistoryInitial.
Print Assumptions ArithmeticFixedHistoryInitial.closed.
Print Assumptions ArithmeticFixedHistoryInitial.from_history.
