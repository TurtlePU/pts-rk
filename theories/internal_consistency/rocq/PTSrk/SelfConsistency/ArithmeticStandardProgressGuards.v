(** Derive the literal deterministic child guards from original Standard paths and the existing normal target. Atomic-source reflection supplies the left application guard; a stopped first child supplies the right guard. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardProgressNodeSyntax ArithmeticStandardProgressSetup ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticStandardAtomicSource ArithmeticReadbackNodeCases ArithmeticReadbackImageSyntax ArithmeticNormalStepProgram.
Module ArithmeticStandardProgressGuards.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardProgressNodeSyntax.ArithmeticStandardProgressNodeSyntax ArithmeticStandardProgressSetup.ArithmeticStandardProgressSetup.

Definition target_children G q B R m N H S n t e x y a b h i j
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (HI:derives G (inputs q B N H S n t e x y a b h i j)) :
 derives G (ArithmeticNormalViews.children q N (Succ B) n x y).
Proof.
 eapply ArithmeticNormalViews.node_children;[exact MN|].
 pose proof (normal_target G q B N H S n t e x y a b h i j HI) as HN.
 destruct q;[|exact HN|];eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact MN|exact HN|discriminate|exact MN|exact HN].
Defined.
Definition left_guard G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q)) (HI:derives G (inputs q B N H S n t e x y a b h i j)) :
 derives G (guard q true B N Q n a).
Proof.
 destruct q;[apply eq_reflexivity|apply eq_reflexivity|].
 eapply ArithmeticStandardAtomicSource.source;[exact (normal G B R m N H S K D Q HM)|exact (old_head G B R m N H S K D Q HM)|exact (old_standard G B R m N H S K D Q HM)|exact (normal_step G B R m N H S K D Q HM)|exact (first G AppNode B N H S n t e x y a b h i j HI)|].
 eapply and_left;exact (target_children G AppNode B R m N H S n t e x y a b h i j (normal G B R m N H S K D Q HM) HI).
Defined.
Definition right_guard G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (models B R m N H S K D Q)) (HI:derives G (inputs q B N H S n t e x y a b h i j))
 (HE:derives G (Eq a x)) : derives G (guard q false B N Q n a).
Proof.
 pose proof (and_left _ _ _ (target_children G q B R m N H S n t e x y a b h i j (normal G B R m N H S K D Q HM) HI)) as HX.
 eapply ArithmeticFactTransport.transport;[|exact HX]. split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
Defined.

End ArithmeticStandardProgressGuards.
