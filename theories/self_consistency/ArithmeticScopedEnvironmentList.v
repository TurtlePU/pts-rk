(** The original two EnvScope clauses yield the existing Scope-list
    certificate. Initial node witnesses then reuse the accepted initializer. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticInitialEnvironmentNodesSyntax ArithmeticInitialEnvironmentNodes ArithmeticReplacementCodeSetup.
Module ArithmeticScopedEnvironmentList.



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
Definition empty_branch G P Q E n l (HM:derives G (models P Q))
 (HB:derives G (Le (ArithmeticEnvironmentInvariantProgram.query n E) (raw_bound P))) :
 branch ArithmeticHereditaryProgram.scope_empty G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P Q n E).
Proof.
 pose proof (push 1 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 1 (raw_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite ArithmeticEnvironmentInvariantProgram.query_rename in PHB.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 1 (raw_bound P) G) (raise 1 (output P Q n E))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Zero;atom GEmpty] [n;l;E] 2 eq_refl (here _ _)) as EE end.
 cbn [nth] in EN,EE.
 eapply output_equal;[exact EN|exact EE|].
 eapply ArithmeticEnvironmentInvariantConstructors.empty;[apply target_model;relax PHM|].
eapply left_equality;[apply symmetry,ArithmeticCallCongruence.call_two_equal;[exact EN|exact EE]|relax PHB].
Defined.
Definition extension_branch G P Q E n l (HM:derives G (models P Q))
 (HP:derives G (before (property P Q) E))
 (HB:derives G (Le (ArithmeticEnvironmentInvariantProgram.query n E) (raw_bound P))) :
 branch ArithmeticHereditaryProgram.scope_extension G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) (output P Q n E).
Proof.
 pose proof (push 4 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite models_rename in PHM.
 pose proof (push 4 (raw_bound P) G _ HB) as PHB;unfold raise in PHB;cbn [rename_formula] in PHB;rewrite ArithmeticEnvironmentInvariantProgram.query_rename in PHB.
 pose proof (push 4 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 unfold branch;change (derives (matrix ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E])::context 4 (raw_bound P) G) (raise 4 (output P Q n E))).
 unfold raise;rewrite output_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 0 eq_refl (here _ _)) as EN;
 pose proof (argument G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Succ (Var 1);binary GExtend (Var 2) (Var 3)] [n;l;E] 2 eq_refl (here _ _)) as EE;
 pose proof (recursive_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS;
 pose proof (external_premise G ArithmeticHereditaryProgram.scope_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.EnvScope [n;l;E]) 0 Scope [Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HT end.
 cbn [nth] in EN,EE.
 eapply output_equal;[exact EN|exact EE|].
 eapply ArithmeticEnvironmentInvariantConstructors.extension;[apply target_model;relax PHM| |exact HT|].
 - eapply use_at;[eapply prior_value;[relax PHP|eapply right_equality;[exact EE|apply first_bound]]|exact HS].
 - eapply left_equality;[apply symmetry,ArithmeticCallCongruence.call_two_equal;[exact EN|exact EE]|relax PHB].
Defined.
Definition point_step G P Q E n l (HM:derives G (models P Q))
 (HP:derives G (before (property P Q) E)) (HS:derives G (scoped P n l E)) : derives G (output P Q n E).
Proof.
 pose proof (target_head G P n l E HS) as HB.
 eapply ArithmeticHereditaryFacts.cases;[|exact (source_model G P Q HM)|exact HS].
 split;[eapply empty_branch;eassumption|split;[eapply extension_branch;eassumption|exact tt]].
Defined.
Definition at_step G P Q E (HM:derives G (models P Q))
 (HP:derives G (before (property P Q) E)) : derives G (at_code P Q E).
Proof.
 pose proof (push 2 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 2 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply point_step;[relax PM|relax PP|apply here].
Defined.
Definition all_lists G P Q (HM:derives G (models P Q)) : derives G (All (property P Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P Q)) end;apply here.
Defined.
Definition forget_length G P Q E n l (HM:derives G (models P Q))
 (HS:derives G (scoped P n l E)) : derives G (output P Q n E).
Proof.
 pose proof (all_elim G _ E (all_lists G P Q HM)) as H;rewrite property_inst in H.
 exact (use_at G P Q E n l H HS).
Defined.
Definition initialize G P Q E n l (HM:derives G (models P Q))
 (HC:derives G (ArithmeticInitialEnvironmentNodesSyntax.models (ArithmeticReplacementCodeSetup.worker P Q)))
 (HS:derives G (scoped P n l E)) (HB:derives G (Le E (entry_bound P))) : derives G (listed P E).
Proof.
 eapply (ArithmeticInitialEnvironmentNodes.initialize _ (ArithmeticReplacementCodeSetup.worker P Q));[exact HC|exact (forget_length G P Q E n l HM HS)|exact HB].
Defined.
End ArithmeticScopedEnvironmentList.
Print Assumptions ArithmeticScopedEnvironmentList.all_lists.
Print Assumptions ArithmeticScopedEnvironmentList.forget_length.
Print Assumptions ArithmeticScopedEnvironmentList.initialize.
