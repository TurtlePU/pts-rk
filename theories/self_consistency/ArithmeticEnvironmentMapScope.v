(** One bounded code induction preserves original environment scope
    under actual maps, at fixed supplied carriers with numeric capacity guards. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticShiftScope ArithmeticHereditaryConstructors.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentMapScopeSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentMapScopeSteps ArithmeticNumericConstructors ArithmeticNumeralDeductions.
Module ArithmeticEnvironmentMapScope.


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
Import ArithmeticEnvironmentMapScopeSyntax.ArithmeticEnvironmentMapScopeSyntax.
Import ArithmeticEnvironmentMapScopeSteps.ArithmeticEnvironmentMapScopeSteps.
Definition point_step G P E n l F (HM:derives G (models P))
 (HP:derives G (before (property P) E)) (HS:derives G (scoped P n l E)) (HF:derives G (mapped P E F))
 (HC:derives G (Le (head n l F) (raw_bound P))) : derives G (output P n l F).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact (environment_model G P HM)|exact HS].
 split;[eapply empty_branch;eassumption|split;[eapply extension_branch;eassumption|exact tt]].
Defined.
Definition at_step G P E (HM:derives G (models P))
 (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 3 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 3 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_scoped G P (HM:derives G (models P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P)) end;apply here.
Defined.
Definition map_scoped G P E n l F (HM:derives G (models P))
 (HS:derives G (scoped P n l E)) (HF:derives G (mapped P E F))
 (HC:derives G (Le (head n l F) (raw_bound P))) : derives G (output P n l F).
Proof.
 pose proof (all_elim G _ E (all_scoped G P HM)) as A;rewrite property_inst in A.
 exact (use_at G P E n l F A HS HF HC).
Defined.
Definition raw_map_scoped G P U E n l F (HM:derives G (models P))
 (MR:derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))))
 (HS:derives G (scoped P n l E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HC:derives G (Le (head n l F) (raw_bound P))) : derives G (output P n l F).
Proof.
 eapply map_scoped;[exact HM|exact HS| |exact HC].
 exact (ArithmeticSharedEnvironmentAgreement.map_preserved G false true (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (raw_table P) E F MR (environment_model G P HM) HF).
Defined.
Definition natural_zero G P (HM:derives G (models P)) : derives G
 (ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [Zero;Zero]).
Proof.
 apply ArithmeticNumericConstructors.zero;[exact (original_model G P HM)|].
 eapply transitive;[|exact (scope_capacity G P HM)].
 apply ArithmeticStructuralCallBounds.pair_monotone.
 - apply ArithmeticNumeralDeductions.order;cbn;lia.
 - apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive]].
Defined.
Definition raw_lift_scoped G P U E n l F (HM:derives G (models P))
 (MR:derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))))
 (HS:derives G (scoped P n l E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HC:derives G (Le (head n (Succ l) (binary GExtend F (unary TVar (nc 0)))) (raw_bound P))) :
 derives G (output P n (Succ l) (binary GExtend F (unary TVar (nc 0)))).
Proof.
 eapply ArithmeticHereditaryConstructors.scope_extension;[exact (environment_model G P HM)| | |exact HC].
 - eapply raw_map_scoped;[exact HM|exact MR|exact HS|exact HF|].
   eapply transitive;[apply head_tail|exact HC].
 - eapply (ArithmeticScopeConstructors.leaf _ true);[exact (original_model G P HM)|exact (natural_zero G P HM)|apply successor_monotone,zero|].
   eapply entry_head;[exact HM|exact HC|apply forget_successor,second_bound].
Defined.
End ArithmeticEnvironmentMapScope.
Print Assumptions ArithmeticEnvironmentMapScope.all_scoped.
Print Assumptions ArithmeticEnvironmentMapScope.raw_map_scoped.
Print Assumptions ArithmeticEnvironmentMapScope.raw_lift_scoped.
