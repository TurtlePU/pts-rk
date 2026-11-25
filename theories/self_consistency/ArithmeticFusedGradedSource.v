(** Bounded induction on the actual normalized source row. Both a window of
    insertions and a binder grade can be chosen anew at a strict premise.
    The physical seed and the original row carrier are fixed throughout. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingRowDescent ArithmeticTypedFamilyInvariant ArithmeticFusedFutureFrameFamily ArithmeticFusedSourceRange
 ArithmeticFusedPathBudget ArithmeticFusedGradedFamily ArithmeticFusedStagedSource.
Module ArithmeticFusedGradedSource.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module F := ArithmeticFusedFutureFrameFamily.ArithmeticFusedFutureFrameFamily.
Module R := ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0 := ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module H := ArithmeticFusedGradedFamily.ArithmeticFusedGradedFamily.
Module I := ArithmeticTypedFamilyInvariant.ArithmeticTypedFamilyInvariant.
Module Staged := ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.

(** The original graded family uses its physical seed as the fixed
    parameter. The row induction is shared with the captured-memory family. *)
Definition observation : Staged.observation.
Proof.
 refine {| Staged.payload:=term; Staged.move:=fun f t=>f t;
   Staged.result_schema:=H.schema; Staged.at_grade:=H.Family |}.
 - intros p f h equal;apply equal.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
Defined.

Definition demand := Staged.demand observation.
Definition support := Staged.support observation.
Definition row := Staged.row observation.
Definition rows := Staged.rows observation.
Definition level := Staged.level observation.
Definition demand_sub := Staged.demand_sub observation.
Definition support_sub := Staged.support_sub observation.
Definition row_sub := Staged.row_sub observation.
Definition rows_sub := Staged.rows_sub observation.
Definition level_sub := Staged.level_sub observation.
Definition level_bounded := Staged.level_bounded observation.
Definition use_row := Staged.use_row observation.
Definition specialize := Staged.specialize observation.
Definition at_typing := Staged.at_typing observation.
Definition child_within := Staged.child_within observation.
Definition child := Staged.child observation.
Definition child_grades := Staged.child_grades.
Definition empty := Staged.empty observation.
Definition advance := Staged.advance observation.
Definition case_deductions := Staged.case_deductions observation.
Definition induction := Staged.induction observation.
Definition original_typing := Staged.original_typing observation.
End ArithmeticFusedGradedSource.
Print Assumptions ArithmeticFusedGradedSource.child.
Print Assumptions ArithmeticFusedGradedSource.child_grades.
Print Assumptions ArithmeticFusedGradedSource.original_typing.
