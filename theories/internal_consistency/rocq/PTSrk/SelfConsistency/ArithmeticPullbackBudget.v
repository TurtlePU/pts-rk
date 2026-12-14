(** Exact budget inequalities for pullback: untouched children, a decremented first child followed by a target step in the second, and zero-prefix beta substitution. Structural counts remain independent of numeric code-storage bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardExtensionBudget ArithmeticStandardSubstitutionBudget ArithmeticMultiplicationOrder.
Module ArithmeticPullbackBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition tail G i k (HE:derives G (Eq i (Succ k))) : derives G (Le k i).
Proof. apply forget_successor;eapply left_equality;[exact HE|apply reflexive]. Defined.
Definition node_left G i j a b z p e
 (HP:derives G (Le (Succ Zero) p)) (HZ:derives G (Le z p))
 (HA:derives G (Le a (ArithmeticStandardExtensionBudget.one_step z i))) (HB:derives G (Le b j))
 (HE:derives G (Eq e (Add Zero (Add i j)))) :
 derives G (Le (Add Zero (Add a b)) (ArithmeticStandardExtensionBudget.one_step p e)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone;exact HB|].
 eapply transitive;[exact (ArithmeticStandardExtensionBudget.node_left G Zero i j z p a HP HZ HA)|].
 apply ArithmeticStandardExtensionBudget.one_step_monotone;[apply reflexive|eapply right_equality;[apply symmetry;exact HE|apply reflexive]].
Defined.
Definition node_right G i j a b z p e
 (HP:derives G (Le (Succ Zero) p)) (HZ:derives G (Le z p))
 (HA:derives G (Le a i)) (HB:derives G (Le b (ArithmeticStandardExtensionBudget.one_step z j)))
 (HE:derives G (Eq e (Add Zero (Add i j)))) :
 derives G (Le (Add Zero (Add a b)) (ArithmeticStandardExtensionBudget.one_step p e)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone;exact HA|].
 eapply transitive;[exact (ArithmeticStandardExtensionBudget.node_right G Zero i j z p b HP HZ HB)|].
 apply ArithmeticStandardExtensionBudget.one_step_monotone;[apply reflexive|eapply right_equality;[apply symmetry;exact HE|apply reflexive]].
Defined.
Definition beta G i l z p e
 (HZ:derives G (Le (Succ Zero) z)) (HP:derives G (Le z p)) (HE:derives G (Le (Add i l) e)) :
 derives G (Le (ArithmeticStandardSubstitutionBudget.charge i z l) (ArithmeticStandardExtensionBudget.one_step p e)).
Proof.
 eapply transitive;[exact (ArithmeticStandardExtensionBudget.scaled_charge G z i l HZ)|].
 apply successor_right;eapply transitive;[apply ArithmeticStandardSubstitutionBudget.product_left;exact HP|apply ArithmeticMultiplicationOrder.right_monotone;exact HE].
Defined.
Definition beta_count G h hf d i l j e
 (EO:derives G (Eq e (Add h (Add j l)))) (EF:derives G (Eq j (Add hf (Add d i)))) : derives G (Le (Add i l) e).
Proof.
 eapply right_equality;[apply symmetry;exact EO|].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticAdditionOrder.left_monotone;eapply right_equality;[apply symmetry;exact EF|].
 do 2 (eapply transitive;[|apply ArithmeticDigitBounds.extend_left]);apply reflexive.
Defined.

End ArithmeticPullbackBudget.
