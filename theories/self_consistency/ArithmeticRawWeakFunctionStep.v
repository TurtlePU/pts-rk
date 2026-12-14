(** Discharge the literal WeakTarget function clause, retaining the actual source context, descriptor and replacement outputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakOperations ArithmeticRawWeakBeta ArithmeticRawWeakFunction ArithmeticRawReplacementProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticPairDeductions.
Module ArithmeticRawWeakFunctionStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax ArithmeticRawWeakOperations.ArithmeticRawWeakOperations ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticPairDeductions.ArithmeticPairDeductions.
Definition function_step G P n k E t d u a b
 (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HEnv:derives G (base_scoped P n k E))
 (HA:derives G (replaced P n E t a)) (HB:derives G (replaced P n E u b))
 (HW:derives G (Le (query WeakTarget [n;a;d;b]) (output_bound P))) :
 branch target_function G (input_bound P) (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
 (query WeakTarget [k;t;d;u]) (output P n a d b).
Proof.
 pose proof (push 5 (input_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM.
 pose proof (push 5 (input_bound P) G _ HP) as PHP;unfold raise in PHP;rewrite before_rename,property_rename in PHP.
 pose proof (push 5 (input_bound P) G _ HEnv) as PHEnv;unfold raise in PHEnv;rewrite base_scoped_rename in PHEnv.
 pose proof (push 5 (input_bound P) G _ HA) as PHA;unfold raise in PHA;rewrite replaced_rename in PHA.
 pose proof (push 5 (input_bound P) G _ HB) as PHB;unfold raise in PHB;rewrite replaced_rename in PHB.
 pose proof (push 5 (input_bound P) G _ HW) as PHW;unfold raise in PHW;cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite output_bound_rename in PHW.
 unfold branch,raise;rewrite output_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;u] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [k;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (query WeakTarget [k;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    pose proof (external_premise C target_function (input_table P) (Succ (input_bound P)) (input_aux P) (Succ (input_bound P))
      (query WeakTarget [k;t;d;u]) 0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
 cbn [nth] in Hscope,HI,HC,HO.
 eapply (transport _ _ _ _ [up 5 n;up 5 a;unary SAppLeft (Var 3);up 5 b]).
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (ArithmeticRawWeakFunction.function_complete _ (up_parameters 5 P)).
   + apply under;exact PHM.
   + apply under;exact PHEnv.
   + eapply prior_value;[apply under;exact PHP|eapply right_equality;[exact HI|apply first_bound]].
   + eapply transport;[|exact HF]. split;[exact Hscope|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   + eapply transport;[|exact HS]. split;[exact Hscope|split;[apply eq_reflexivity|exact tt]].
   + eapply transport;[|apply under;exact PHA].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply eq_reflexivity|exact tt]]]].
   + eapply transport;[|apply under;exact PHB].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;exact HO|split;[apply eq_reflexivity|exact tt]]]].
   + eapply left_equality;[apply symmetry;apply call_equal|apply under;exact PHW].
     split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawWeakFunctionStep.
