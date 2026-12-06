(** Positive head prefixes yield a genuine first normal step and an exact counted continuation, without any Normal-target assumption. Reuse the accepted progress-front construction for all annotated constructors. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardProgressSetup ArithmeticStandardProgressHead ArithmeticStandardProgressSyntax ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticHeadPathFront ArithmeticStandardViews ArithmeticScopeConstructors.
Module ArithmeticStandardPositiveFront.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors.

Definition positive_result G B D Q n t j u
 (HJ:derives G (Le (Succ Zero) j)) (HR:derives G (ArithmeticStandardProgressSyntax.result B D Q n t j u)) :
 derives G (ArithmeticStandardProgressSyntax.positive B D Q n t j u).
Proof.
 eapply or_elim;[exact HR| |apply here].
 apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
 eapply right_equality;[eapply and_right;apply here|apply under;exact HJ].
Defined.
Definition leaf G variable B R m N H S K D Q n t j a
 (HM:derives G (ArithmeticStandardProgressSetup.models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j (unary (leaf_tag variable) a)))
 (HH:derives G (ArithmeticHeadPathProgram.fact B H n t j (unary (leaf_tag variable) a)))
 (HJ:derives G (Le (Succ Zero) j)) :
 derives G (ArithmeticStandardProgressSyntax.positive B D Q n t j (unary (leaf_tag variable) a)).
Proof. eapply positive_result;[exact HJ|].
 eapply ArithmeticStandardProgressHead.leaf_positive;[exact HM|exact HF|].
 eapply ArithmeticHeadPathFront.positive_front;[exact (ArithmeticStandardProgressSetup.old_head G B R m N H S K D Q HM)|exact HH|exact HJ].
Defined.
Definition node G q B R m N H S K D Q n t e x y a b h i j
 (HM:derives G (ArithmeticStandardProgressSetup.models B R m N H S K D Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t e (binary (tag q) x y)))
 (HV:derives G (ArithmeticStandardViews.point q B S B H n t e x y a b h i j))
 (HH:derives G (Le (Succ Zero) h)) :
 derives G (ArithmeticStandardProgressSyntax.positive B D Q n t e (binary (tag q) x y)).
Proof.
 eapply positive_result.
 - eapply right_equality;[apply symmetry;eapply and_left;exact HV|].
   eapply transitive;[exact HH|apply extend_right].
 - eapply ArithmeticStandardProgressHead.node_positive;[exact HM|exact HF|exact HV|].
   eapply ArithmeticHeadPathFront.positive_front;[exact (ArithmeticStandardProgressSetup.old_head G B R m N H S K D Q HM)| |exact HH].
   eapply and_right;eapply and_right;eapply and_right;exact HV.
Defined.

End ArithmeticStandardPositiveFront.
