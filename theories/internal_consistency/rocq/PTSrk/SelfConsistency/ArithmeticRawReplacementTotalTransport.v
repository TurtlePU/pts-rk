(** Transport the full constructed certificate, including its numeric envelope and output scope, along actual EA equalities. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.
Module ArithmeticRawReplacementTotalTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawReplacementTotalSetup.ArithmeticRawReplacementTotalSetup ArithmeticRawReplacementTotalSyntax.ArithmeticRawReplacementTotalSyntax.
Definition input_equal G P m n L t s (E:derives G (Eq t s))
 (H:derives G (certificate P m n L t)) : derives G (certificate P m n L s).
Proof.
 pose proof (eq_subst G t s (certificate (rename_parameters Datatypes.S P) (shift_term m) (shift_term n) (shift_term L) (Var 0))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;exact (D E H).
Defined.
Definition source_context_equal G P m n L t s (E:derives G (Eq m s))
 (H:derives G (certificate P m n L t)) : derives G (certificate P s n L t).
Proof.
 pose proof (eq_subst G m s (certificate (rename_parameters Datatypes.S P) (Var 0) (shift_term n) (shift_term L) (shift_term t))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;exact (D E H).
Defined.
Definition target_context_equal G P m n L t s (E:derives G (Eq n s))
 (H:derives G (certificate P m n L t)) : derives G (certificate P m s L t).
Proof.
 pose proof (eq_subst G n s (certificate (rename_parameters Datatypes.S P) (shift_term m) (Var 0) (shift_term L) (shift_term t))) as D.
 unfold inst in D;rewrite !certificate_subst,!parameters_inst,!instantiate_shift_term in D;exact (D E H).
Defined.
Definition contexts_equal G P m n L t p q (HM:derives G (Eq m p)) (HN:derives G (Eq n q))
 (H:derives G (certificate P m n L t)) : derives G (certificate P p q L t).
Proof. eapply target_context_equal;[exact HN|eapply source_context_equal;[exact HM|exact H]]. Defined.

End ArithmeticRawReplacementTotalTransport.
