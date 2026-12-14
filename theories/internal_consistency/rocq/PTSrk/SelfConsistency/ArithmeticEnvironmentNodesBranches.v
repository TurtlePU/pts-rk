(** The four literal raw lookup/map clauses preserve bounded entry counts. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticEnvironmentNodesSyntax.
Module ArithmeticEnvironmentNodesBranches.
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
Import ArithmeticEnvironmentNodesSyntax.ArithmeticEnvironmentNodesSyntax.
Definition get_zero_branch G P E i v
 (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HL:derives G (listed P E)) :
 branch ArithmeticRawReplacementProgram.get_zero G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Get [E;i;v]) (entry P v).
Proof.
 pose proof (push 2 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 2 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 2 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 unfold branch;change (derives (matrix ArithmeticRawReplacementProgram.get_zero (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Get [E;i;v])::context 2 (raw_bound P) G) (raise 2 (entry P v))).
 unfold raise;rewrite entry_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.get_zero (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get)
 [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;i;v] 0 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.get_zero (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get)
 [binary GExtend (Var 0) (Var 1);Zero;Var 1] [E;i;v] 2 eq_refl (here _ _)) as EO end.
 cbn [nth] in EI,EO.
 match goal with |-derives ?G _=>
 assert (LL:derives G (listed (up_parameters 2 P) (binary GExtend (Var 0) (Var 1)))) by (eapply listed_equal;[apply symmetry;exact EI|relax PHL]);
 pose proof (ArithmeticEnvironmentNodes.extension_view G (list_bound (up_parameters 2 P)) (node_bound (up_parameters 2 P)) (node_table (up_parameters 2 P)) (list_table (up_parameters 2 P)) (entry_bound (up_parameters 2 P)) (Var 0) (Var 1) (list_model G (up_parameters 2 P) (under _ _ _ PHM)) LL) as LV end.
 eapply entry_equal;[exact EO|eapply and_right;exact LV].
Defined.
Definition get_successor_branch G P E i v
 (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HL:derives G (listed P E)) :
 branch ArithmeticRawReplacementProgram.get_successor G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Get [E;i;v]) (entry P v).
Proof.
 pose proof (push 4 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 unfold branch;change (derives (matrix ArithmeticRawReplacementProgram.get_successor (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Get [E;i;v])::context 4 (raw_bound P) G) (raise 4 (entry P v))).
 unfold raise;rewrite entry_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.get_successor (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get)
 [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;i;v] 0 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.get_successor (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get)
 [binary GExtend (Var 0) (Var 1);Succ (Var 2);Var 3] [E;i;v] 2 eq_refl (here _ _)) as EO end.
 cbn [nth] in EI,EO.
 match goal with |-derives ?G _=>
 assert (LL:derives G (listed (up_parameters 4 P) (binary GExtend (Var 0) (Var 1)))) by (eapply listed_equal;[apply symmetry;exact EI|relax PHL]);
 pose proof (ArithmeticEnvironmentNodes.extension_view G (list_bound (up_parameters 4 P)) (node_bound (up_parameters 4 P)) (node_table (up_parameters 4 P)) (list_table (up_parameters 4 P)) (entry_bound (up_parameters 4 P)) (Var 0) (Var 1) (list_model G (up_parameters 4 P) (under _ _ _ PHM)) LL) as LV end.
 match goal with |-derives ?G _=>pose proof (recursive_premise G ArithmeticRawReplacementProgram.get_successor (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Get [E;i;v])
 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Get) [Var 0;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HG end.
 eapply entry_equal;[exact EO|].
 eapply use_get;[eapply prior_value;[relax PHP|eapply right_equality;[exact EI|apply first_bound]]|eapply and_left;exact LV|exact HG].
Defined.
Definition shift_empty_branch G P E F
 (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HL:derives G (listed P E)) (HF:derives G (mapped P E F)) :
 branch ArithmeticRawReplacementProgram.shift_empty G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F]) (listed P F).
Proof.
 pose proof (push 0 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 0 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 0 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 0 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite mapped_rename in PHF.
 unfold branch;change (derives (matrix ArithmeticRawReplacementProgram.shift_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F])::context 0 (raw_bound P) G) (raise 0 (listed P F))).
 unfold raise;rewrite listed_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.shift_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map)
 [atom GEmpty;atom GEmpty] [E;F] 0 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.shift_empty (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map)
 [atom GEmpty;atom GEmpty] [E;F] 1 eq_refl (here _ _)) as EO end.
 cbn [nth] in EI,EO.
 eapply listed_equal;[exact EO|].
 eapply ArithmeticEnvironmentNodes.empty;[apply list_model;relax PHM|].
 apply list_head;[relax PHM|].
 eapply left_equality;[apply symmetry;exact EO|].
 apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 0 P)) (Succ (raw_bound (up_parameters 0 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [up 0 E;up 0 F] 1 (under _ _ _ PHF)).
Defined.
Definition shift_extension_branch G P E F
 (HM:derives G (conditions P)) (HP:derives G (before (property P) E))
 (HL:derives G (listed P E)) (HF:derives G (mapped P E F)) :
 branch ArithmeticRawReplacementProgram.shift_extension G (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P))
 (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F]) (listed P F).
Proof.
 pose proof (push 4 (raw_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (raw_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 4 (raw_bound P) G _ HL) as PHL;unfold raise in PHL;rewrite listed_rename in PHL.
 pose proof (push 4 (raw_bound P) G _ HF) as PHF;unfold raise in PHF;rewrite mapped_rename in PHF.
 unfold branch;change (derives (matrix ArithmeticRawReplacementProgram.shift_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F])::context 4 (raw_bound P) G) (raise 4 (listed P F))).
 unfold raise;rewrite listed_rename.
 match goal with |-derives ?G _=>
 pose proof (argument G ArithmeticRawReplacementProgram.shift_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 0 eq_refl (here _ _)) as EI;
 pose proof (argument G ArithmeticRawReplacementProgram.shift_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map)
 [binary GExtend (Var 0) (Var 1);binary GExtend (Var 2) (Var 3)] [E;F] 1 eq_refl (here _ _)) as EO end.
 cbn [nth] in EI,EO.
 match goal with |-derives ?G _=>
 assert (LL:derives G (listed (up_parameters 4 P) (binary GExtend (Var 0) (Var 1)))) by (eapply listed_equal;[apply symmetry;exact EI|relax PHL]);
 pose proof (ArithmeticEnvironmentNodes.extension_view G (list_bound (up_parameters 4 P)) (node_bound (up_parameters 4 P)) (node_table (up_parameters 4 P)) (list_table (up_parameters 4 P)) (entry_bound (up_parameters 4 P)) (Var 0) (Var 1) (list_model G (up_parameters 4 P) (under _ _ _ PHM)) LL) as LV end.
 match goal with |-derives ?G _=>
 pose proof (recursive_premise G ArithmeticRawReplacementProgram.shift_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F])
 0 (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HG;
 pose proof (external_premise G ArithmeticRawReplacementProgram.shift_extension (syntax_table P) (Succ (syntax_bound P)) (raw_table P) (Succ (raw_bound P)) (ArithmeticRawReplacementProgram.query ArithmeticRawReplacementProgram.Map [E;F])
 0 Shift [Zero;Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 eapply listed_equal;[exact EO|].
 eapply ArithmeticEnvironmentNodes.extend_entry;[apply list_model;relax PHM| | |].
 - eapply use_map;[eapply prior_value;[relax PHP|eapply right_equality;[exact EI|apply first_bound]]|eapply and_left;exact LV|exact HG].
 - eapply shift_entry;[relax PHM|exact HS|eapply and_right;exact LV].
 - apply list_head;[relax PHM|].
   eapply left_equality;[apply symmetry;exact EO|].
   apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (raw_table (up_parameters 4 P)) (Succ (raw_bound (up_parameters 4 P))) (ArithmeticRawReplacementProgram.slot ArithmeticRawReplacementProgram.Map) [up 4 E;up 4 F] 1 (under _ _ _ PHF)).
Defined.
End ArithmeticEnvironmentNodesBranches.
