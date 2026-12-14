(** Discharge the literal original weak function rule under a bounded offset, retaining the exact rule descriptor and annotated input fields. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticWeakOffsetFunction ArithmeticNormalizedProgram ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticStructuralCallBounds.
Module ArithmeticWeakOffsetFunctionStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition function_step G P n k e t d u a b
 (HM:derives G (conditions P)) (HP:derives G (before (property P) t))
 (HK:derives G (Le k n)) (HV:derives G (Le e (src_bound P)))
 (HA:derives G (shifted P k e t a)) (HB:derives G (shifted P k e u b))
 (HW:derives G (Le (query WeakTarget [Add n e;a;d;b]) (out_aux_bound P))) :
 branch target_function G (src_bound P) (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
 (query WeakTarget [n;t;d;u]) (output P (Add n e) a d b).
Proof.
 pose proof (push 5 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 5 (src_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite before_rename,property_rename in PHP.
 pose proof (push 5 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 5 (src_bound P) G _ HV) as PHV;unfold raise in PHV. cbn [rename_formula] in PHV.
 pose proof (push 5 (src_bound P) G _ HA) as PHA;unfold raise in PHA. rewrite shifted_rename in PHA.
 pose proof (push 5 (src_bound P) G _ HB) as PHB;unfold raise in PHB. rewrite shifted_rename in PHB.
 pose proof (push 5 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW.
 unfold branch,raise;rewrite output_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 0 eq_refl (here _ _)) as Hscope;
    pose proof (argument C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 1 eq_refl (here _ _)) as HI;
    pose proof (argument C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 2 eq_refl (here _ _)) as HC;
    pose proof (argument C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (slot WeakTarget) [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;t;d;u] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 0 (slot WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HF;
    pose proof (external_premise C target_function (src_original P) (Succ (src_bound P)) (src_aux P) (Succ (src_bound P))
      (query WeakTarget [n;t;d;u]) 0 Scope [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS
  end.
 cbn [nth] in Hscope,HI,HC,HO.
 eapply (transport _ _ _ _ [Add (up 5 n) (up 5 e);up 5 a;unary SAppLeft (Var 3);up 5 b]).
 - split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HC|split;[apply eq_reflexivity|exact tt]]]].
 - eapply (ArithmeticWeakOffsetFunction.function_complete _ (up_parameters 5 P)).
   + apply under;exact PHM.
   + apply under;exact PHK.
   + apply under;exact PHV.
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


End ArithmeticWeakOffsetFunctionStep.
