(** Numerical bounded induction derives original Scope at every bounded offset in the same fixed finite models. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticOffsetShiftEnvelopes ArithmeticModelCarrier ArithmeticShiftScope ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftTotality ArithmeticOffsetScopeSyntax ArithmeticOffsetScopeOperations ArithmeticOffsetScopeConstruction.
Module ArithmeticOffsetScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetScopeSyntax.ArithmeticOffsetScopeSyntax ArithmeticOffsetScopeOperations.ArithmeticOffsetScopeOperations ArithmeticOffsetScopeConstruction.ArithmeticOffsetScopeConstruction.
Definition all_offsets G P B A n k t (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (limit (offset_bound P)) (completion_bound P)))
 (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t])) : derives G (All (property P B n k t)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply imp_intro;eapply zero_range;[relax HM|relax MA|relax HC|relax HF]|].
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S MA) as PA;rewrite model_rename in PA.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S CS) as PS;cbn [rename_formula] in PS;rewrite limit_rename in PS.
 pose proof (renaming _ _ Datatypes.S HK) as PK.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 apply all_intro,imp_intro;rewrite property_next;apply imp_intro.
 eapply successor_range;[relax PM|relax PA|relax PC|relax PS|apply here|relax PK|relax PF|].
 eapply imp_elim;[apply under,here|apply ArithmeticCallBounds.forget_successor,here].
Defined.
Definition scope_offset G P B A n k d t u (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (limit (offset_bound P)) (completion_bound P)))
 (HD:derives G (Le d B)) (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HU:derives G (renamed P k d t u)) : derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n d;u]).
Proof.
 pose proof (all_elim G _ d (all_offsets G P B A n k t HM MA HC CS HK HF)) as H;rewrite property_inst in H.
 exact (use_range G P n k t d u (imp_elim _ _ _ H HD) HU).
Defined.
End ArithmeticOffsetScope.
Print Assumptions ArithmeticOffsetScope.all_offsets.
Print Assumptions ArithmeticOffsetScope.scope_offset.
