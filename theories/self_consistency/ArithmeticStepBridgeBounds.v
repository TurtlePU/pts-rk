(** Literal query capacities for weak/normal steps and their annotated recursive children. Descriptor removal and binder-aware child calls are EA deductions; equal-carrier original-step bounds follow directly from the accepted source facts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticStructuralCallBounds ArithmeticShiftCallBounds ArithmeticPairDeductions.
Module ArithmeticStepBridgeBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticShiftCallBounds.ArithmeticShiftCallBounds.

Definition drop_descriptor G n t d u : derives G
 (Le (ArithmeticOriginalStepProgram.query n t u) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|]]].
 apply forget_successor,ArithmeticPairDeductions.right_bound.
Defined.
Definition first_call G op q n a b x y : derives G
 (Le (invoke op [n;a;x]) (invoke op [n;binary (tag q) a b;binary (tag q) x y])).
Proof.
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|]].
 apply pair_monotone;[apply forget_successor,first_bound|].
 apply pair_monotone;[apply forget_successor,first_bound|apply reflexive].
Defined.
Definition second_call G op q n a b x y : derives G
 (Le (invoke op [next q n;b;y]) (invoke op [n;binary (tag q) a b;binary (tag q) x y])).
Proof.
 apply pair_monotone;[apply reflexive|].
 destruct q.
 - apply binder_payload,pair_first_double;[apply second_double|apply pair_monotone;[apply forget_successor,second_bound|apply reflexive]].
 - apply binder_payload,pair_first_double;[apply second_double|apply pair_monotone;[apply forget_successor,second_bound|apply reflexive]].
 - apply pair_monotone;[apply reflexive|apply pair_monotone;[apply forget_successor,second_bound|]].
   apply pair_monotone;[apply forget_successor,second_bound|apply reflexive].
Defined.
Definition equal_bound G n t u a b c W (HN:derives G (Eq n a)) (HT:derives G (Eq t b)) (HU:derives G (Eq u c))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query a b c) W)) : derives G (Le (ArithmeticOriginalStepProgram.query n t u) W).
Proof. eapply left_equality;[|exact HB]. apply symmetry,call_equal;split;[exact HN|split;[exact HT|split;[exact HU|exact tt]]]. Defined.
Definition weak_bound G B N n t d u (HF:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u])) : derives G (Le (ArithmeticOriginalStepProgram.query n t u) B).
Proof. eapply transitive;[apply drop_descriptor|apply reflects;eapply and_left;exact HF]. Defined.
Definition normal_bound G V Q n t u (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u])) : derives G (Le (ArithmeticOriginalStepProgram.query n t u) V).
Proof. apply reflects;eapply and_left;exact HF. Defined.

End ArithmeticStepBridgeBounds.
