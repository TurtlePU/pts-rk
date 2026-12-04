(** Construct the predecessor offset witness and reuse original Shift scope preservation to close the numerical induction step. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCoherenceSetup ArithmeticCallBounds ArithmeticInterchangeCarrier ArithmeticOffsetShiftCases ArithmeticShiftConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticAdditionOrder ArithmeticOffsetShiftEnvelopes ArithmeticModelCarrier ArithmeticShiftScope ArithmeticOffsetShiftZero ArithmeticOffsetShiftCoherenceSyntax ArithmeticOffsetShiftCoherence ArithmeticOffsetShiftTotality ArithmeticOffsetScopeSyntax ArithmeticOffsetScopeOperations.
Module ArithmeticOffsetScopeConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticOffsetShiftCoherenceSetup.ArithmeticOffsetShiftCoherenceSetup ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticOffsetScopeSyntax.ArithmeticOffsetScopeSyntax ArithmeticOffsetScopeOperations.ArithmeticOffsetScopeOperations.
Definition zero_range G P B A n k t (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (HF:derives G (fact A (Succ B) Scope [n;t])) : derives G (range P n k t Zero).
Proof.
 pose proof (push 1 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (offset_bound P) G _ MA) as PA;unfold raise in PA;rewrite model_rename in PA.
 pose proof (push 1 (offset_bound P) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (push 1 (offset_bound P) G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply zero_value;[apply under;exact PM|apply under;exact PA|apply under;exact PC|apply under;exact PF|apply here].
Defined.
Definition successor_point G P B A n k d t u (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (limit (offset_bound P)) (completion_bound P)))
 (HD:derives G (Le (Succ d) B)) (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HP:derives G (range P n k t d)) (HU:derives G (renamed P k (Succ d) t u)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) Scope [Add n (Succ d);u]).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (renaming _ _ Datatypes.S CS) as PS;cbn [rename_formula] in PS;rewrite limit_rename in PS.
 pose proof (renaming _ _ Datatypes.S HD) as PD.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite range_rename in PP.
 pose proof (renaming _ _ Datatypes.S HU) as PU;rewrite renamed_rename in PU.
 eapply ex_elim;[exact (ArithmeticOffsetShiftTotality.shift_total G B A (offset_bound P) (syntax_table P) (offset_table P) d n k t
 MA (original_model G P HM) (offset_model G P HM) HC (ArithmeticCallBounds.forget_successor _ _ _ HD) HK HF)|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>assert (Hmid:derives C (renamed (rename_parameters Datatypes.S P) (shift_term k) (shift_term d) (shift_term t) (Var 0))) end.
 - eapply and_right;eapply and_right;apply here.
 - eapply (successor_value _ (rename_parameters Datatypes.S P));[apply under;exact PM|apply under;exact PC|apply under;exact PS|apply under;exact PD|apply under;exact PF| | |apply under;exact PU].
   + eapply use_range;[apply under;exact PP|exact Hmid].
   + exact (ArithmeticOffsetShiftCoherence.adjacent _ _ _ _ _ _ _ (under _ _ _ PM) Hmid (under _ _ _ PU)).
Defined.
Definition successor_range G P B A n k d t (HM:derives G (conditions P)) (MA:derives G (model B A (Succ B)))
 (HC:derives G (Le (ArithmeticOffsetShiftEnvelopes.limit B) (offset_bound P)))
 (CS:derives G (Le (limit (offset_bound P)) (completion_bound P)))
 (HD:derives G (Le (Succ d) B)) (HK:derives G (Le k n)) (HF:derives G (fact A (Succ B) Scope [n;t]))
 (HP:derives G (range P n k t d)) : derives G (range P n k t (Succ d)).
Proof.
 pose proof (push 1 (offset_bound P) G _ HM) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 1 (offset_bound P) G _ MA) as PA;unfold raise in PA;rewrite model_rename in PA.
 pose proof (push 1 (offset_bound P) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticOffsetShiftEnvelopes.limit_rename in PC.
 pose proof (push 1 (offset_bound P) G _ CS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite limit_rename in PS.
 pose proof (push 1 (offset_bound P) G _ HD) as PD.
 pose proof (push 1 (offset_bound P) G _ HK) as PK.
 pose proof (push 1 (offset_bound P) G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
 pose proof (push 1 (offset_bound P) G _ HP) as PP;unfold raise in PP;rewrite range_rename in PP.
 unfold range;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply successor_point;[apply under;exact PM|apply under;exact PA|apply under;exact PC|apply under;exact PS|apply under;exact PD|apply under;exact PK|apply under;exact PF|apply under;exact PP|apply here].
Defined.
End ArithmeticOffsetScopeConstruction.
Print Assumptions ArithmeticOffsetScopeConstruction.successor_range.
