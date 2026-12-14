(** Every strictly positive original Head path starts at a non-lambda, including paths ending in a lambda. The identity clause is excluded by its literal zero count; the step clause reuses the existing WeakTarget source-shape proof. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHeadNonLambda ArithmeticHeadPathProgram ArithmeticHeadPathZero ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.
Module ArithmeticHeadPositiveNonLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases.

Definition identity_branch G B N H W Q n t j u
 (HJ:derives G (Le (Succ Zero) j)) :
 branch ArithmeticHeadPathProgram.identity_rule G B N (Succ B) H (Succ B) (ArithmeticHeadPathProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 2 B G _ HJ) as PJ;unfold raise in PJ;cbn [rename_formula rename_term] in PJ.
 pose proof (ArithmeticHeadPathZero.identity_branch G B N (Succ B) H n t j u) as HE.
 unfold branch,raise in HE;cbn [rename_formula rename_term] in HE.
 unfold branch;apply false_elim;eapply imp_elim;[apply successor_impossible|].
 eapply right_equality;[eapply and_left;exact HE|apply under;exact PJ].
Defined.
Definition transport G B R m N H W Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MS:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HF:derives G (ArithmeticHeadPathProgram.fact B H n t j u))
 (HJ:derives G (Le (Succ Zero) j))
 (HB:derives G (Le (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.NonLambda [t]) W)) :
 derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G B N H W Q n t j u HJ)|].
 split;[exact (ArithmeticHeadNonLambda.step_branch G B R m N B H W Q n t j u MN MS HB)|exact tt].
Defined.

End ArithmeticHeadPositiveNonLambda.
