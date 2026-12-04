(** Recover both actual application offset node views and use the smaller-source weak-transport induction hypothesis. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier ArithmeticOffsetShiftNodeView ArithmeticWeakOffsetFunctionValues ArithmeticNormalizedProgram.
Module ArithmeticWeakOffsetFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakOffsetSetup.ArithmeticWeakOffsetSetup ArithmeticWeakOffsetSyntax.ArithmeticWeakOffsetSyntax ArithmeticWeakOffsetCarrier.ArithmeticWeakOffsetCarrier.
Definition with_input G P n k e f u w g a b ff uu
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HL:derives G (Le e (src_bound P)))
  (HP:derives G (at_code P f))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (IP:derives G (ArithmeticOffsetShiftNodeView.point AppNode (offset_table P) (Succ (offset_bound P)) k e f u a ff uu))
  (HO:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;binary TApp g u;b]))
  (HW:derives G (Le (query WeakTarget [Add n e;a;unary SAppLeft w;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;unary SAppLeft w;b]).
Proof.
  pose proof (ArithmeticOffsetShiftNodeView.node_view G AppNode (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e g u b (offset_model G P HM) HO) as HV.
  pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (offset_bound P) G _ HL) as PHL;unfold raise in PHL.
  pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP.
  pose proof (push 2 (offset_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
  pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (offset_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticOffsetShiftNodeView.point_rename in PIP.
  pose proof (push 2 (offset_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (offset_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
  unfold ArithmeticOffsetShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite unary_rename.
  eapply (ArithmeticWeakOffsetFunctionValues.values_complete _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHL|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition function_complete G P n k e f u w g a b
  (HM:derives G (conditions P))
  (HK:derives G (Le k n))
  (HL:derives G (Le e (src_bound P)))
  (HP:derives G (at_code P f))
  (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot WeakTarget) [n;f;w;g]))
  (HS:derives G (fact (src_original P) (Succ (src_bound P)) Scope [n;u]))
  (HI:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;binary TApp f u;a]))
  (HO:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;e;binary TApp g u;b]))
  (HW:derives G (Le (query WeakTarget [Add n e;a;unary SAppLeft w;b]) (out_aux_bound P))) :
  derives G (fact (out_aux P) (Succ (out_aux_bound P)) (slot WeakTarget) [Add n e;a;unary SAppLeft w;b]).
Proof.
  pose proof (ArithmeticOffsetShiftNodeView.node_view G AppNode (offset_bound P) (offset_syntax P) (Succ (offset_bound P)) (offset_table P) k e f u a (offset_model G P HM) HI) as HV.
  pose proof (push 2 (offset_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
  pose proof (push 2 (offset_bound P) G _ HK) as PHK;unfold raise in PHK.
  pose proof (push 2 (offset_bound P) G _ HL) as PHL;unfold raise in PHL.
  pose proof (push 2 (offset_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP.
  pose proof (push 2 (offset_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
  pose proof (push 2 (offset_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
  pose proof (push 2 (offset_bound P) G _ HI) as PHI;unfold raise in PHI. rewrite fact_rename in PHI;cbn [map rename_term] in PHI. rewrite binary_rename in PHI.
  pose proof (push 2 (offset_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite fact_rename in PHO;cbn [map rename_term] in PHO. rewrite binary_rename in PHO.
  pose proof (push 2 (offset_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
  unfold ArithmeticOffsetShiftNodeView.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
  unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite unary_rename.
  eapply (with_input _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHL|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply here|apply under;exact PHO|apply under;exact PHW].
Defined.

End ArithmeticWeakOffsetFunction.
