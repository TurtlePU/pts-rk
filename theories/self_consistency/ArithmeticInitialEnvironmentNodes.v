(** Bounded induction constructs the environment node invariant from
    the original scoped-list certificate. Entry counts are conclusions. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticInitialEnvironmentNodesSyntax.
Module ArithmeticInitialEnvironmentNodes.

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
Import ArithmeticInitialEnvironmentNodesSyntax.ArithmeticInitialEnvironmentNodesSyntax.
Definition empty_branch G P E n (HM:derives G (models P))
 (HP:derives G (before (property P) E)) (HS:derives G (source P n E))
 (HB:derives G (Le E (entry_bound P))) :
 branch (ArithmeticEnvironmentInvariantProgram.empty_rule) G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) (listed P E).
Proof.
 pose proof (push 1 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 1 (raw_bound P) G _ HS) as PS;unfold raise in PS;rewrite source_rename in PS.
 pose proof (push 1 (raw_bound P) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch;change (derives (matrix (ArithmeticEnvironmentInvariantProgram.empty_rule) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticEnvironmentInvariantProgram.query n E)::context 1 (raw_bound P) G) (raise 1 (listed P E))).
 unfold raise;rewrite listed_rename.
 match goal with |-derives ?G _=>pose proof (argument G (ArithmeticEnvironmentInvariantProgram.empty_rule) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) Context [Var 0;atom GEmpty] [n;E] 1 eq_refl (here _ _)) as EE end.
 cbn [nth] in EE.
 eapply listed_equal;[exact EE|].
 eapply ArithmeticEnvironmentNodes.empty;[apply target_model;relax PM|].
 eapply left_equality;[eapply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EE]|].
 eapply target_head;[relax PM|relax PS].
Defined.
Definition extension_branch G P E n (HM:derives G (models P))
 (HP:derives G (before (property P) E)) (HS:derives G (source P n E))
 (HB:derives G (Le E (entry_bound P))) :
 branch (ArithmeticEnvironmentInvariantProgram.extension_rule Scope) G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticEnvironmentInvariantProgram.query n E) (listed P E).
Proof.
 pose proof (push 3 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 3 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 3 (raw_bound P) G _ HS) as PS;unfold raise in PS;rewrite source_rename in PS.
 pose proof (push 3 (raw_bound P) G _ HB) as PB;unfold raise in PB;cbn [rename_formula] in PB.
 unfold branch;change (derives (matrix (ArithmeticEnvironmentInvariantProgram.extension_rule Scope) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticEnvironmentInvariantProgram.query n E)::context 3 (raw_bound P) G) (raise 3 (listed P E))).
 unfold raise;rewrite listed_rename.
 match goal with |-derives ?G _=>pose proof (argument G (ArithmeticEnvironmentInvariantProgram.extension_rule Scope) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) Context [Var 0;binary GExtend (Var 1) (Var 2)] [n;E] 1 eq_refl (here _ _)) as EE end.
 cbn [nth] in EE.
 eapply listed_equal;[exact EE|].
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G (ArithmeticEnvironmentInvariantProgram.extension_rule Scope) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticEnvironmentInvariantProgram.query n E)
 0 Context [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
 pose proof (external_premise G (ArithmeticEnvironmentInvariantProgram.extension_rule Scope) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticEnvironmentInvariantProgram.query n E)
 0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HV end.
 eapply ArithmeticEnvironmentNodes.extend_entry;[apply target_model;relax PM| | |].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact EE|apply first_bound]]|exact HT|].
   eapply transitive;[apply forget_successor,first_bound|].
   eapply left_equality;[apply symmetry;exact EE|relax PB].
 - eapply ArithmeticScopedNodeWitness.bounded;[apply original_model;relax PM|apply counter_model;relax PM|apply counter_capacity;relax PM|exact HV|].
   eapply transitive;[apply forget_successor,second_bound|].
   eapply left_equality;[apply symmetry;exact EE|relax PB].
 - eapply left_equality;[eapply ArithmeticShiftNodesSyntax.query_equal;[apply eq_reflexivity|apply symmetry;exact EE]|].
   eapply target_head;[relax PM|relax PS].
Defined.
Definition point_step G P E n (HM:derives G (models P))
 (HP:derives G (before (property P) E)) (HS:derives G (source P n E))
 (HB:derives G (Le E (entry_bound P))) : derives G (listed P E).
Proof.
 eapply ArithmeticEnvironmentInvariantProgram.cases;[|exact (source_model G P HM)|exact HS].
 split;[eapply empty_branch;eassumption|split;[eapply extension_branch;eassumption|exact tt]].
Defined.
Definition at_step G P E (HM:derives G (models P))
 (HP:derives G (before (property P) E)) : derives G (at_code P E).
Proof.
 pose proof (push 1 (raw_bound P) G _ HM) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 (raw_bound P) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PP|apply under,here|apply here].
Defined.
Definition all_initial G P (HM:derives G (models P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 apply all_intro,imp_intro;eapply at_step;[relax PM|].
 match goal with |-derives ?G _=>refine (eq_rect _ (fun A=>derives G A) _ _ (past_property P)) end;apply here.
Defined.
Definition initialize G P E n (HM:derives G (models P))
 (HS:derives G (source P n E)) (HB:derives G (Le E (entry_bound P))) : derives G (listed P E).
Proof.
 pose proof (all_elim G _ E (all_initial G P HM)) as K;rewrite property_inst in K.
 exact (use_at G P E n K HS HB).
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp (models (EnvironmentNodeParameters (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))
 (All (property (EnvironmentNodeParameters (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 9 apply all_intro;apply imp_intro;apply all_initial;apply here. Defined.
End ArithmeticInitialEnvironmentNodes.
Print Assumptions ArithmeticInitialEnvironmentNodes.initialize.
Print Assumptions ArithmeticInitialEnvironmentNodes.universal.
