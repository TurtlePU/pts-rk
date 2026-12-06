(** Eliminate both original application-substitution witnesses for the weak function congruence. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax ArithmeticWeakSubstitutionFunctionValues ArithmeticNormalizedProgram ArithmeticSubstitutionNodeView.
Module ArithmeticWeakSubstitutionFunction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticWeakSubstitutionSetup.ArithmeticWeakSubstitutionSetup ArithmeticWeakSubstitutionSyntax.ArithmeticWeakSubstitutionSyntax.
Definition with_input G P n k v f u d g a b ff uu va
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HP:derives G (at_code P f)) (HF:derives G (source P n f d g)) (HS:derives G (scoped P (Succ n) u))
 (IP:derives G (ArithmeticSubstitutionNodeView.point AppNode (src_original P) (Succ (src_bound P)) k v f u a ff uu va))
 (HO:derives G (substituted P k v (binary TApp g u) b))
 (HW:derives G (Le (query WeakTarget [n;a;unary SAppLeft d;b]) (out_aux_bound P))) : derives G (output P n a (unary SAppLeft d) b).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G AppNode (src_bound P) (src_original P) k v g u b (source_original G P HM) HO) as HL.
 pose proof (push 3 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 3 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 3 (src_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite scoped_rename in PHV.
 pose proof (push 3 (src_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP.
 pose proof (push 3 (src_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite source_rename in PHF.
 pose proof (push 3 (src_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite scoped_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 3 (src_bound P) G _ IP) as PIP;unfold raise in PIP. rewrite ArithmeticSubstitutionNodeView.point_rename in PIP.
 pose proof (push 3 (src_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite substituted_rename,binary_rename in PHO.
 pose proof (push 3 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
 unfold ArithmeticSubstitutionNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,unary_rename.
 eapply (ArithmeticWeakSubstitutionFunctionValues.values_complete _ (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply under;exact PIP|apply here|apply under;exact PHW].
Defined.
Definition function_complete G P n k v f u d g a b
 (HM:derives G (conditions P)) (HK:derives G (Le k n)) (HV:derives G (scoped P n v))
 (HP:derives G (at_code P f)) (HF:derives G (source P n f d g)) (HS:derives G (scoped P (Succ n) u))
 (HI:derives G (substituted P k v (binary TApp f u) a))
 (HO:derives G (substituted P k v (binary TApp g u) b))
 (HW:derives G (Le (query WeakTarget [n;a;unary SAppLeft d;b]) (out_aux_bound P))) : derives G (output P n a (unary SAppLeft d) b).
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view G AppNode (src_bound P) (src_original P) k v f u a (source_original G P HM) HI) as HL.
 pose proof (push 3 (src_bound P) G _ HM) as PHM;unfold raise in PHM. rewrite conditions_rename in PHM.
 pose proof (push 3 (src_bound P) G _ HK) as PHK;unfold raise in PHK.
 pose proof (push 3 (src_bound P) G _ HV) as PHV;unfold raise in PHV. rewrite scoped_rename in PHV.
 pose proof (push 3 (src_bound P) G _ HP) as PHP;unfold raise in PHP. rewrite at_rename in PHP.
 pose proof (push 3 (src_bound P) G _ HF) as PHF;unfold raise in PHF. rewrite source_rename in PHF.
 pose proof (push 3 (src_bound P) G _ HS) as PHS;unfold raise in PHS. rewrite scoped_rename in PHS;cbn [rename_term] in PHS.
 pose proof (push 3 (src_bound P) G _ HI) as PHI;unfold raise in PHI. rewrite substituted_rename,binary_rename in PHI.
 pose proof (push 3 (src_bound P) G _ HO) as PHO;unfold raise in PHO. rewrite substituted_rename,binary_rename in PHO.
 pose proof (push 3 (src_bound P) G _ HW) as PHW;unfold raise in PHW. cbn [rename_formula] in PHW;unfold query in PHW;rewrite invoke_rename in PHW;cbn [map rename_term] in PHW;rewrite unary_rename in PHW.
 unfold ArithmeticSubstitutionNodeView.result in HL;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HL].
 unfold raise;rewrite output_rename,unary_rename.
 eapply (with_input _ (up_parameters 3 P));[apply under;exact PHM|apply under;exact PHK|apply under;exact PHV|apply under;exact PHP|apply under;exact PHF|apply under;exact PHS|apply here|apply under;exact PHO|apply under;exact PHW].
Defined.

End ArithmeticWeakSubstitutionFunction.
