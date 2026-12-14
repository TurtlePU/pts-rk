(** Original scope of the actual raw binder body, using only the existing totality setup and its actual map. No interchange models are retained for this scope lemma. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax ArithmeticRawReplacementScope ArithmeticIteratedEnvironmentZero ArithmeticRawIteratedEnvironment ArithmeticRawReplacementProgram.
Module ArithmeticRawBinderScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax ArithmeticRawIteratedEnvironment.ArithmeticRawIteratedEnvironment.

Definition add_one G a : derives G (Eq (Add a (Succ Zero)) (Succ a)).
Proof. eapply transitivity;[apply arithmetic,addition_successor|apply successor;apply arithmetic,addition_zero]. Defined.
Definition body_scope G Q n k E D t h
 (HM:derives G (conditions Q)) (HE:derives G (base_scoped Q n k E))
 (HS:derives G (source Q (Succ k) t))
 (HF:derives G (ArithmeticRawReplacementProgram.fact (raw_table Q) (Succ (bound Q)) ArithmeticRawReplacementProgram.Map [E;D]))
 (HJ:derives G (output Q (Succ n) (lifted D) t h)) : derives G (scoped Q (Succ n) h).
Proof.
 assert (HB:derives G (Le (Succ Zero) (source_bound Q))).
 { eapply transitive;[apply successor_monotone,ArithmeticOrderDeductions.zero|].
   apply reflects;exact (field_bound G (source_table Q) (Succ (source_bound Q)) Scope [Succ k;t] 0 HS). }
 pose proof (ArithmeticIteratedEnvironmentZero.zero_fact G (environments Q) n k E (environment_conditions G Q HM) HE) as HZ.
 pose proof (ArithmeticRawIteratedEnvironment.advance G Q Zero n k E E D HM HB HE HZ HF) as ST.
 eapply transport;[|eapply (ArithmeticRawReplacementScope.at_offset G Q t n k E (Succ Zero) (lifted D) h);
 [exact HM|exact HE| | | |]].
 - split;[apply add_one|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact HS];split;[apply symmetry,add_one|split;[apply eq_reflexivity|exact tt]].
 - eapply and_left;exact ST.
 - eapply transport;[|eapply and_right;exact ST];
   split;[apply symmetry;apply arithmetic,addition_successor|split;[apply symmetry;apply arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|exact HJ];split;[apply symmetry,add_one|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticRawBinderScope.
