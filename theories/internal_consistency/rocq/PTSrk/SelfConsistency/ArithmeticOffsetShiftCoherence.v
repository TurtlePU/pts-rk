(** Closed EA coherence of adjacent offset outputs: construct the original
    Shift from both accepted auxiliary facts. Existence is supplied separately. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticIndexOffset ArithmeticOffsetShiftIndexSyntax ArithmeticOffsetShiftIndexView ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftCoherenceVariables ArithmeticOffsetShiftCoherenceNodes ArithmeticOffsetShiftCoherenceSteps.
Module ArithmeticOffsetShiftCoherence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticOffsetShiftCoherenceSyntax.ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherenceOperations.ArithmeticOffsetShiftCoherenceOperations ArithmeticOffsetShiftCoherenceSteps.ArithmeticOffsetShiftCoherenceSteps.
Definition point_step G P t k d u v (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) : derives G (shifted P k u v).
Proof.
 eapply ArithmeticOffsetShiftProgram.cases;[|exact (offset_model G P HM)|exact HU].
 split;[exact (leaf_step G false false P t k d u v HM HU HV)|].
 split;[exact (leaf_step G true false P t k d u v HM HU HV)|].
 split;[exact (leaf_step G true true P t k d u v HM HU HV)|].
 split;[exact (node_step G P PiNode t k d u v HM HP HU HV)|].
 split;[exact (node_step G P LamNode t k d u v HM HP HU HV)|].
 split;[exact (node_step G P AppNode t k d u v HM HP HU HV)|exact tt].
Defined.
Definition at_step G P t (HM:derives G (conditions P)) (HP:derives G (before (property P) t)) : derives G (at_code P t).
Proof.
 pose proof (push 4 (offset_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 4 (offset_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PHM|relax PHP|apply under,here|apply here].
Defined.
Definition all_coherent G P (HM:derives G (conditions P)) : derives G (All (property P)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite conditions_rename in PHM.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact PHM|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property P)) end.
 apply here.
Defined.
Definition adjacent G P k d t u v (HM:derives G (conditions P))
 (HU:derives G (renamed P k d t u)) (HV:derives G (renamed P k (Succ d) t v)) : derives G (shifted P k u v).
Proof. pose proof (all_elim G _ t (all_coherent G P HM)) as H;rewrite property_inst in H;exact (use_at G P t k d u v H HU HV). Defined.
Definition universal : derives [] (All (All (All (All (All
 (Imp (conditions (OffsetShiftCoherenceParameters (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))
 (All (property (OffsetShiftCoherenceParameters (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)))))))))).
Proof. repeat apply all_intro;apply imp_intro,all_coherent,here. Defined.
End ArithmeticOffsetShiftCoherence.
Print Assumptions ArithmeticOffsetShiftCoherence.adjacent.
Print Assumptions ArithmeticOffsetShiftCoherence.universal.
