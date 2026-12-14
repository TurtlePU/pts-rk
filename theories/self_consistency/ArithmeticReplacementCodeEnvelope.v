(** Actual simultaneous raw replacement satisfies an elementary code
    envelope at one fixed capacity. The changing exponent is bounded by the
    invariant's reserve; no output bound or recursive success is assumed. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSetup.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeReserves ArithmeticTermNodesPositive.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementCodeCases.
Module ArithmeticReplacementCodeEnvelope.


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
Import ArithmeticReplacementCodeSetup.ArithmeticReplacementCodeSetup.
Import ArithmeticReplacementCodeReserves.ArithmeticReplacementCodeReserves.
Import ArithmeticReplacementCodeSyntax.ArithmeticReplacementCodeSyntax.
Import ArithmeticReplacementCodeCases.ArithmeticReplacementCodeCases.
Definition point_step G P U K L C t n l E u d e (HM:derives G (models P U K L C))
 (HP:derives G (before (property P U K L C) t)) (HI:derives G (inputs P U K L C t n l E u d e)) :
 derives G (result P K L e d u).
Proof.
 eapply ArithmeticRawReplacementProgram.cases;[|exact (raw_model G (worker P U) (worker_models G P U K L C HM))|exact (data_replacement G P U K L C t n l E u d e HI)].
 split;[exact (sort_branch G P U K L C t n l E u d e HM HI)|].
 split;[exact (variable_branch G P U K L C t n l E u d e HM HI)|].
 split;[exact (binder_branch G P U K L C false t n l E u d e HM HP HI)|].
 split;[exact (binder_branch G P U K L C true t n l E u d e HM HP HI)|].
 split;[exact (application_branch G P U K L C t n l E u d e HM HP HI)|exact tt].
Defined.
Definition at_step G P U K L C t (HM:derives G (models P U K L C))
 (HP:derives G (before (property P U K L C) t)) : derives G (at_code P U K L C t).
Proof.
 pose proof (push 6 (range P C) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 6 (range P C) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_envelopes G P U K L C (HM:derives G (models P U K L C)) : derives G (All (property P U K L C)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P U K L C)) end;apply here.
Defined.
Definition bound G P U K L C t n l E u d e (HM:derives G (models P U K L C))
 (HI:derives G (inputs P U K L C t n l E u d e)) : derives G (result P K L e d u).
Proof.
 pose proof (all_elim G _ t (all_envelopes G P U K L C HM)) as H;rewrite property_inst in H.
 exact (use_at G P U K L C t n l E u d e H HI).
Defined.
Definition code_bound G P U K L C t n l E u d e (HM:derives G (models P U K L C))
 (HI:derives G (inputs P U K L C t n l E u d e)) : derives G (Le u (Exp C)).
Proof.
 eapply ArithmeticReplacementCodeBudget.code_reserve;[exact (source_budget G P K L C n l d e (data_reserves G P U K L C t n l E u d e HI))|].
 exact (bound G P U K L C t n l E u d e HM HI).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 13
 (Imp (models (EnvironmentNodeParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4)) (Var 3) (Var 2) (Var 1) (Var 0))
 (All (property (EnvironmentNodeParameters (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4)) (Var 3) (Var 2) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 13 apply all_intro;apply imp_intro;apply all_envelopes;apply here. Defined.
End ArithmeticReplacementCodeEnvelope.
Print Assumptions ArithmeticReplacementCodeEnvelope.all_envelopes.
Print Assumptions ArithmeticReplacementCodeEnvelope.bound.
Print Assumptions ArithmeticReplacementCodeEnvelope.code_bound.
Print Assumptions ArithmeticReplacementCodeEnvelope.universal.
