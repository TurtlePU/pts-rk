(** Actual sort and variable branches. At the selected index the operand is the variable itself. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticOperationLeaves ArithmeticSubstitutionVariableValues.
From BinderConstruction Require Index.

Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments.
Definition sort_step G W T k w t h u (HM:derives G (model W T (Succ W)))
 (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : branch shift_sort G W T (Succ W) (invoke Shift [Succ k;t;h]) (Eq u t).
Proof.
 pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C shift_sort T (Succ W) Shift [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [Succ k;t;h] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C shift_sort T (Succ W) Shift [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [Succ k;t;h] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C shift_sort T (Succ W) Shift [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [Succ k;t;h] 2 eq_refl (here _ _)) as HO;
 assert (HF:derives C (fact (up 3 T) (Succ (up 3 W)) Substitute [up 3 k;up 3 w;unary TSort (Var 1);up 3 u]))
 end.
 - eapply ArithmeticFactTransport.transport;[|relax PU].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticEquality.transitivity;[|exact HI].
   eapply ArithmeticOperationLeaves.substitution_sort_value;[relax PM|exact HF]. Defined.
Definition below_step G W T k w t h u (IX:derives G(Index.at_index W T k w)) (HM:derives G (model W T (Succ W)))
 (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : branch shift_below G W T (Succ W) (invoke Shift [Succ k;t;h]) (Eq u t).
Proof.
 pose proof (push 3 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 3 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
 pose proof(push 3 W G _ IX) as PI;unfold raise in PI;rewrite Index.index_ren in PI.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C shift_below T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [Succ k;t;h] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C shift_below T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [Succ k;t;h] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C shift_below T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 1)] [Succ k;t;h] 2 eq_refl (here _ _)) as HO;
 assert (HF:derives C (fact (up 3 T) (Succ (up 3 W)) Substitute [up 3 k;up 3 w;unary TVar (Var 1);up 3 u]))
 end.
 - eapply ArithmeticFactTransport.transport;[|relax PU].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticEquality.transitivity;[|exact HI].
   match goal with |-derives (?F::?C) _ =>pose(row:=here C F) end.
   pose(num:=premise _ shift_below T (Succ W) (invoke Shift [Succ k;t;h]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl row).
   pose(guard:=and_left _ _ _ (tests _ shift_below T (Succ W) (invoke Shift [Succ k;t;h]) row)).
   match goal with |- derives ?C _ => assert(bd:derives C (Le (Var 2) (up 3 k))) end;[ apply reflects;eapply right_equality;[exact HK|exact guard]|].
   eapply or_elim;[exact(discrete _ _ _ bd)| |].
   + match goal with |-derives ?C _=>assert(num':derives C (fact (up 3 T) (Succ(up 3 W)) Natural[Var 1;up 3 k])) end;
       [eapply two_equal;[apply eq_reflexivity|apply here|apply under;exact num]|].
     eapply ArithmeticEquality.transitivity;[eapply ArithmeticSubstitutionVariableValues.selected_value;[relax PM|exact num'|apply under;exact HF]|].
     eapply Index.identifies;[relax PM|relax PI|exact num'].
   + eapply ArithmeticSubstitutionVariableValues.below_value;[relax PM|apply under;exact num|apply here|apply under;exact HF].
Qed.
Definition above_step G W T k w t h u (HM:derives G (model W T (Succ W)))
 (HU:derives G (fact T (Succ W) Substitute [k;w;h;u])) : branch shift_above G W T (Succ W) (invoke Shift [Succ k;t;h]) (Eq u t).
Proof.
 pose proof (push 4 W G _ HM) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 4 W G _ HU) as PU;unfold raise in PU;rewrite fact_rename in PU;cbn [map] in PU.
 unfold branch,raise;cbn [rename_formula].
 match goal with |-derives ?C _=>
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [Succ k;t;h] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [Succ k;t;h] 1 eq_refl (here _ _)) as HI;
 pose proof (argument C shift_above T (Succ W) Shift [Var 0;unary TVar (Var 1);unary TVar (Var 3)] [Succ k;t;h] 2 eq_refl (here _ _)) as HO;
 assert (HF:derives C (fact (up 4 T) (Succ (up 4 W)) Substitute [up 4 k;up 4 w;unary TVar (Var 3);up 4 u]))
 end.
 - eapply ArithmeticFactTransport.transport;[|relax PU].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticEquality.transitivity;[|exact HI].
   eapply ArithmeticSubstitutionVariableValues.above_value;[relax PM| | | |exact HF].
   + exact (premise _ shift_above T (Succ W) (invoke Shift [Succ k;t;h]) 1 Natural [Var 3;Succ (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)).
   + exact (premise _ shift_above T (Succ W) (invoke Shift [Succ k;t;h]) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)).
   + eapply transitive;[apply successor_right,reflexive|].
     eapply left_equality;[exact HK|exact (and_left _ _ _ (tests _ shift_above T (Succ W) (invoke Shift [Succ k;t;h]) (here _ _)))]. Qed.
Print Assumptions below_step.
