(** Eliminate both actual raw application replacements to construct the original weak function clause. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawWeakSetup ArithmeticRawWeakSyntax ArithmeticRawWeakOperations ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementProgram ArithmeticRawReplacementNodeView ArithmeticRawReplacementFunctionality ArithmeticNormalizedProgram ArithmeticWeakReadbackConstructors ArithmeticReadbackShiftNodeValues ArithmeticRawWeakFunctionValues.
Module ArithmeticRawWeakFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticRawWeakSetup.ArithmeticRawWeakSetup ArithmeticRawWeakSyntax.ArithmeticRawWeakSyntax ArithmeticRawWeakOperations.ArithmeticRawWeakOperations.
Definition with_input G P n k E f u d g a b ff uu D0
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HP:derives G (at_code P f))
 (HF:derives G (source P k f d g))
 (HS:derives G (scoped P k u))
 (IP:derives G (ArithmeticRawReplacementNodeView.point AppNode (ArithmeticRawReplacementTotalSetup.raw_table (total P)) (Succ (bound P)) n E f u a ff uu D0))
 (HO:derives G (replaced P n E (binary TApp g u) b))
 (HW:derives G (Le (query WeakTarget [n;a;unary SAppLeft d;b]) (output_bound P))) : derives G (output P n a (unary SAppLeft d) b).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G AppNode (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) n E g u b (raw_model G P HM) HO) as HL.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHM.
 pose proof (push 3 (bound P) G _ HEnv) as PHEnv;unfold raise in PHEnv. rewrite base_scoped_rename in PHEnv;cbn [map rename_term] in PHEnv;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHEnv.
 pose proof (push 3 (bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP;cbn [map rename_term] in PHP;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHP.
 pose proof (push 3 (bound P) G _ HF) as PHF;unfold raise in PHF. rewrite source_rename in PHF;cbn [map rename_term] in PHF;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHF.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS. rewrite scoped_rename in PHS;cbn [map rename_term] in PHS;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHS.
 pose proof (push 3 (bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticRawReplacementNodeView.point_rename in PIP;cbn [map rename_term] in PIP;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PIP.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHW.

 unfold ArithmeticRawReplacementNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,unary_rename.
 eapply (ArithmeticRawWeakFunctionValues.values_complete _ (up_parameters 3 P));[relax PHM|relax PHEnv|relax PHP|relax PHF|relax PHS|relax PIP|apply here|relax PHW].
Defined.
Definition function_complete G P n k E f u d g a b
 (HM:derives G (conditions P))
 (HEnv:derives G (base_scoped P n k E))
 (HP:derives G (at_code P f))
 (HF:derives G (source P k f d g))
 (HS:derives G (scoped P k u))
 (HI:derives G (replaced P n E (binary TApp f u) a))
 (HO:derives G (replaced P n E (binary TApp g u) b))
 (HW:derives G (Le (query WeakTarget [n;a;unary SAppLeft d;b]) (output_bound P))) : derives G (output P n a (unary SAppLeft d) b).
Proof.
 pose proof (ArithmeticRawReplacementNodeView.node_view G AppNode (bound P) (ArithmeticRawReplacementTotalSetup.syntax_table (total P)) (Succ (bound P)) (ArithmeticRawReplacementTotalSetup.raw_table (total P)) n E f u a (raw_model G P HM) HI) as HL.
 pose proof (push 3 (bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM;cbn [map rename_term] in PHM;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHM.
 pose proof (push 3 (bound P) G _ HEnv) as PHEnv;unfold raise in PHEnv. rewrite base_scoped_rename in PHEnv;cbn [map rename_term] in PHEnv;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHEnv.
 pose proof (push 3 (bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP;cbn [map rename_term] in PHP;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHP.
 pose proof (push 3 (bound P) G _ HF) as PHF;unfold raise in PHF. rewrite source_rename in PHF;cbn [map rename_term] in PHF;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHF.
 pose proof (push 3 (bound P) G _ HS) as PHS;unfold raise in PHS. rewrite scoped_rename in PHS;cbn [map rename_term] in PHS;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHS.
 pose proof (push 3 (bound P) G _ HO) as PHO;unfold raise in PHO. rewrite replaced_rename in PHO;cbn [map rename_term] in PHO;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHO.
 pose proof (push 3 (bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite ?bound_rename,?output_bound_rename,?binary_rename,?unary_rename in PHW.

 unfold ArithmeticRawReplacementNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,unary_rename.
 eapply (with_input _ (up_parameters 3 P));[relax PHM|relax PHEnv|relax PHP|relax PHF|relax PHS|apply here|relax PHO|relax PHW].
Defined.

End ArithmeticRawWeakFunction.
