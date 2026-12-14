(** A bounded environment-code induction proves affine envelopes for
    the literal map and binder lift, reusing EnvScope length. The raw worker
    interface follows from the already proved common-carrier agreement. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentCodeSteps.
Module ArithmeticEnvironmentCodeEnvelope.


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
Import ArithmeticEnvironmentCodeSteps.ArithmeticEnvironmentCodeSteps.
Definition point_step G P K e E n l F (HM:derives G (models P K))
 (HP:derives G (before (property P K e) E))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E)) (HF:derives G (mapped P E F))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E)) : derives G (output P K e l F).
Proof.
 eapply ArithmeticHereditaryFacts.cases;[|exact (environment_model G P K HM)|exact HS].
 split;[eapply empty_branch;eassumption|split;[eapply extension_branch;eassumption|exact tt]].
Defined.
Definition at_step G P K e E (HM:derives G (models P K))
 (HP:derives G (before (property P K e) E)) : derives G (at_code P K e E).
Proof.
 pose proof (push 3 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_envelopes G P K e (HM:derives G (models P K)) : derives G (All (property P K e)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P K e)) end;apply here.
Defined.
Definition map_bound G P K e E n l F (HM:derives G (models P K))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E)) (HF:derives G (mapped P E F))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E)) : derives G (output P K e l F).
Proof.
 pose proof (all_elim G _ E (all_envelopes G P K e HM)) as A;rewrite property_inst in A.
 exact (use_at G P K e E n l F A HS HL HF HK HE).
Defined.
Definition raw_map_bound G P K e U E n l F (HM:derives G (models P K))
 (MR:derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E)) : derives G (output P K e l F).
Proof.
 eapply map_bound;[exact HM|exact HS|exact HL| |exact HK|exact HE].
 exact (ArithmeticSharedEnvironmentAgreement.map_preserved G false true (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (raw_table P) E F MR (environment_model G P K HM) HF).
Defined.
Definition raw_lift_bound G P K e U E n l F (HM:derives G (models P K))
 (MR:derives G (ArithmeticRawReplacementProgram.model (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) U (Succ (raw_bound P))))
 (HS:derives G (scoped P n l E)) (HL:derives G (listed P E))
 (HF:derives G (ArithmeticRawReplacementProgram.fact U (Succ (raw_bound P)) ArithmeticRawReplacementProgram.Map [E;F]))
 (HK:derives G (Le (Add n (entry_bound P)) K)) (HE:derives G (envelope e E))
 (HB:derives G (Le (Succ Zero) (entry_bound P))) :
 derives G (output P K e (Succ l) (binary GExtend F (unary TVar (nc 0)))).
Proof.
 apply ArithmeticEnvironmentCodeBudget.extension;[exact (raw_map_bound G P K e U E n l F HM MR HS HL HF HK HE)|].
 apply ArithmeticEnvironmentCodeBudget.fresh;exact HB.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11
 (Imp (models (EnvironmentNodeParameters (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Var 1))
 (All (property (EnvironmentNodeParameters (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Var 1) (Var 0)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;apply imp_intro;apply all_envelopes;apply here. Defined.
End ArithmeticEnvironmentCodeEnvelope.
Print Assumptions ArithmeticEnvironmentCodeEnvelope.map_bound.
Print Assumptions ArithmeticEnvironmentCodeEnvelope.raw_map_bound.
Print Assumptions ArithmeticEnvironmentCodeEnvelope.raw_lift_bound.
Print Assumptions ArithmeticEnvironmentCodeEnvelope.universal.
