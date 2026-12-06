(** An original bounded offset of a variable has a bounded variable output. Reuse the existing variable-shape result; derive its code from the literal offset rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases ArithmeticOffsetShiftIndexView ArithmeticShiftVariableShape ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticOffsetVariableShape.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition branch_view G above W R T k d a u :
 branch (ArithmeticOffsetShiftIndexView.variable_rule above) G W R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) (ArithmeticShiftVariableShape.result W u).
Proof.
 set (l:=ArithmeticOffsetShiftIndexView.locals above).
 unfold branch;rewrite ArithmeticOffsetShiftIndexView.variable_size;fold l;unfold raise;rewrite ArithmeticShiftVariableShape.result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticOffsetShiftIndexView.variable_rule above) R (Succ W) T (Succ W) Shift
 [Var 0;Var 1;unary TVar (Var 2);unary TVar (ArithmeticOffsetShiftIndexView.output above)] [k;d;unary TVar a;u] 3
 ltac:(destruct above;reflexivity) (here _ _)) as HO;
 assert (HN:derives C (fact (up l R) (Succ (up l W)) Natural
 [ArithmeticOffsetShiftIndexView.output above;ArithmeticOffsetShiftIndexView.value above (Var 3) (Var 1)])) by
 (destruct above;[exact (external_premise _ ArithmeticOffsetShiftProgram.above_rule R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 1 Natural [Var 4;Add (Var 3) (Var 1)] ltac:(cbn;lia) eq_refl (here _ _))|
 exact (external_premise _ ArithmeticOffsetShiftProgram.below_rule R (Succ W) T (Succ W)
 (invoke Shift [k;d;unary TVar a;u]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _))]) end.
 rewrite ArithmeticOffsetShiftIndexView.variable_size in HO;fold l in HO;cbn [nth] in HO.
 eapply ArithmeticShiftVariableShape.introduce;[apply reflects;exact (field_bound _ _ _ Natural
 [ArithmeticOffsetShiftIndexView.output above;ArithmeticOffsetShiftIndexView.value above (Var 3) (Var 1)] 0 HN)|apply symmetry;exact HO]. Defined.
Definition variable_view G W R T k d a u
 (HM:derives G (ArithmeticOffsetShiftProgram.model W R (Succ W) T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;d;unary TVar a;u])) : derives G (ArithmeticShiftVariableShape.result W u).
Proof. eapply run;[|exact (ArithmeticOffsetShiftCases.leaf_invert G true W R (Succ W) T (Succ W) k d a u HM HF)].
 split;[apply (branch_view _ false)|split;[apply (branch_view _ true)|exact tt]]. Defined.

End ArithmeticOffsetVariableShape.
