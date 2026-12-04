(** Align the two actual singleton identity tails, quote their normal entries, and insert the actual argument readback. No singleton readback witness is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentQuotation ArithmeticEnvironmentReadbackProgram ArithmeticEnvironmentReadbackConstructors ArithmeticNormalIdentity ArithmeticNormalEnvironmentBounds ArithmeticIdentityEnvironmentFunctionality ArithmeticPushEnvironmentViews ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticStructuralCallBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticSingleReadbackSyntax.
Module ArithmeticSingleReadbackValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticSingleReadbackSyntax.ArithmeticSingleReadbackSyntax.
Definition values G P n u v c E F D J (HM:derives G (conditions P))
 (HE:derives G (base P n u D E)) (HF:derives G (base P n v J F))
 (HR:derives G (readback P n u c v))
 (HB:derives G (Le (ArithmeticEnvironmentReadbackProgram.query n E F (budget P)) (bound P))) :
 derives G (reads P n E F).
Proof.
 pose proof (and_right _ _ _ HE) as ID.
 pose proof (and_right _ _ _ HF) as IJ.
 pose proof (ArithmeticIdentityEnvironmentFunctionality.identity_unique G (syntax_bound P) (worker_bound P) (syntax_table P) (worker_table P) n D J
  (original_model G P HM) (worker_model G P HM) ID IJ) as EQ.
 assert (EE:derives G (Eq E (binary GExtend D u))) by (eapply and_left;exact HE).
 assert (EF:derives G (Eq F (binary GExtend D v))).
 { eapply transitivity;[eapply and_left;exact HF|apply binary_equal;[apply symmetry;exact EQ|apply eq_reflexivity]]. }
 assert (HD:derives G (reads P n (binary GExtend D u) (binary GExtend D v))).
 { eapply ArithmeticEnvironmentReadbackConstructors.extension;
   [exact (ArithmeticEnvironmentQuotationSyntax.output_model G (quoting P) (quotation_conditions G P HM))|
    exact (identity_reads G P n D HM ID)|exact HR| |].
   - apply reflects;exact (field_bound G (readback_table P) (Succ (budget P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;c;v] 2 HR).
   - eapply left_equality;[apply call_equal|exact HB].
     split;[apply eq_reflexivity|split;[exact EE|split;[exact EF|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply transport;[|exact HD];split;[apply eq_reflexivity|split;[apply symmetry;exact EE|split;[apply symmetry;exact EF|split;[apply eq_reflexivity|exact tt]]]].
Defined.

End ArithmeticSingleReadbackValues.
