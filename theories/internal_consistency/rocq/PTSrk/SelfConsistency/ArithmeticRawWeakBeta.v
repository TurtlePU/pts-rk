(** Use the actual raw application and annotated-lambda views for beta transport; the independently proved beta law supplies the new contractum. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakOperations ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticRawReplacementFunctionality ArithmeticNormalizedProgram ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues ArithmeticRawWeakBetaValues.
Module ArithmeticRawWeakBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax ArithmeticRawWeakOperations.ArithmeticRawWeakOperations.
Definition with_application G P n k E ann body arg da du u a b f arg1 D0
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HD:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P k ann))
 (HB:derives G (scoped P (Succ k) body))
 (HC:derives G (scoped P k arg))
 (HS:derives G (original P Substitute [Zero;arg;body;u]))
 (HU:derives G (scoped P k u))
 (HY:derives G (replaced P n E u b))
 (IP:derives G (ArithmeticRawReplacementNodeView.point AppNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E (binary TLam ann body) arg a f arg1 D0))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (output_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G LamNode (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) n E ann body f (raw_model G P HM) (and_left _ _ _ (and_right _ _ _ IP))) as HL.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHM.
 pose proof (push 3 (bound P) G _ HEnv) as PHEnv;unfold raise in PHEnv. rewrite base_scoped_rename in PHEnv;cbn [map rename_term] in PHEnv;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHEnv.
 pose proof (push 3 (bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHD.
 pose proof (push 3 (bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHE.
 pose proof (push 3 (bound P) G _ HA) as PHA;unfold raise in PHA. rewrite scoped_rename in PHA;cbn [map rename_term] in PHA;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHA.
 pose proof (push 3 (bound P) G _ HB) as PHB;unfold raise in PHB. rewrite scoped_rename in PHB;cbn [map rename_term] in PHB;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHB.
 pose proof (push 3 (bound P) G _ HC) as PHC;unfold raise in PHC. rewrite scoped_rename in PHC;cbn [map rename_term] in PHC;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHC.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS. rewrite original_rename in PHS;cbn [map rename_term] in PHS;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHS.
 pose proof (push 3 (bound P) G _ HU) as PHU;unfold raise in PHU. rewrite scoped_rename in PHU;cbn [map rename_term] in PHU;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHU.
 pose proof (push 3 (bound P) G _ HY) as PHY;unfold raise in PHY. rewrite replaced_rename in PHY;cbn [map rename_term] in PHY;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHY.
 pose proof (push 3 (bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticRawReplacementNodeView.point_rename in PIP;cbn [map rename_term] in PIP;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PIP.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHW.

 unfold ArithmeticRawReplacementNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,binary_rename.
 eapply (ArithmeticRawWeakBetaValues.values_complete _ (up_parameters 3 P));[relax PHM|relax PHEnv|relax PHD|relax PHE|relax PHA|relax PHB|relax PHC|relax PHS|relax PHU|relax PHY|relax PIP|apply here|relax PHW].
Defined.
Definition beta_complete G P n k E ann body arg da du u a b
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HD:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [da]))
 (HE:derives G (fact (input_aux P) (Succ (input_bound P)) (slot NShape) [du]))
 (HA:derives G (scoped P k ann))
 (HB:derives G (scoped P (Succ k) body))
 (HC:derives G (scoped P k arg))
 (HS:derives G (original P Substitute [Zero;arg;body;u]))
 (HU:derives G (scoped P k u))
 (HY:derives G (replaced P n E u b))
 (Hinput:derives G (replaced P n E (binary TApp (binary TLam ann body) arg) a))
 (HW:derives G (Le (query WeakTarget [n;a;binary SContract da du;b]) (output_bound P))) : derives G (output P n a (binary SContract da du) b).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G AppNode (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) n E (binary TLam ann body) arg a (raw_model G P HM) Hinput) as HL.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHM.
 pose proof (push 3 (bound P) G _ HEnv) as PHEnv;unfold raise in PHEnv. rewrite base_scoped_rename in PHEnv;cbn [map rename_term] in PHEnv;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHEnv.
 pose proof (push 3 (bound P) G _ HD) as PHD;unfold raise in PHD. rewrite fact_rename in PHD;cbn [map rename_term] in PHD;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHD.
 pose proof (push 3 (bound P) G _ HE) as PHE;unfold raise in PHE. rewrite fact_rename in PHE;cbn [map rename_term] in PHE;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHE.
 pose proof (push 3 (bound P) G _ HA) as PHA;unfold raise in PHA. rewrite scoped_rename in PHA;cbn [map rename_term] in PHA;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHA.
 pose proof (push 3 (bound P) G _ HB) as PHB;unfold raise in PHB. rewrite scoped_rename in PHB;cbn [map rename_term] in PHB;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHB.
 pose proof (push 3 (bound P) G _ HC) as PHC;unfold raise in PHC. rewrite scoped_rename in PHC;cbn [map rename_term] in PHC;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHC.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS. rewrite original_rename in PHS;cbn [map rename_term] in PHS;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHS.
 pose proof (push 3 (bound P) G _ HU) as PHU;unfold raise in PHU. rewrite scoped_rename in PHU;cbn [map rename_term] in PHU;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHU.
 pose proof (push 3 (bound P) G _ HY) as PHY;unfold raise in PHY. rewrite replaced_rename in PHY;cbn [map rename_term] in PHY;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHY.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHW.

 unfold ArithmeticRawReplacementNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,binary_rename.
 eapply (with_application _ (up_parameters 3 P));[relax PHM|relax PHEnv|relax PHD|relax PHE|relax PHA|relax PHB|relax PHC|relax PHS|relax PHU|relax PHY|apply here|relax PHW].
Defined.

End ArithmeticRawWeakBeta.
