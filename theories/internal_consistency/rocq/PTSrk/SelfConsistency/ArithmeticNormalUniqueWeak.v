(** A weak clause in either normal-step model agrees with the other actual normal step. The bridge uses the proved cross-carrier weak/normal agreement and retains the explicit original source model required for substitution functionality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakNormal ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticNormalUniqueWeak.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition weak_branch G B C R N V P W Q n t u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v])) :
 branch ArithmeticNormalStepProgram.weak_rule G V N (Succ B) P (Succ V)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) (Eq u v).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 4 V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.fact_rename in PS;cbn [map rename_term] in PS.
 unfold branch;rewrite ArithmeticNormalStepProgram.weak_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) P (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) P (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) P (Succ V) Context [Var 0;Var 1;Var 3] [n;t;u] 2 eq_refl (here _ _)) as EU;
 pose proof (external_premise Ctx ArithmeticNormalStepProgram.weak_rule N (Succ B) P (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,ES,EU.
 eapply ArithmeticWeakNormal.agree;[apply under;exact PR|apply under;exact PN|apply under;exact PQ| |apply under;exact PS].
 eapply ArithmeticFactTransport.transport;[|exact HW];split;[exact EN|split;[exact ES|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
Defined.
Definition other_weak G B C R N V P W Q n t u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u])) :
 branch ArithmeticNormalStepProgram.weak_rule G W N (Succ B) Q (Succ W)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;v]) (Eq u v).
Proof.
 pose proof (weak_branch G B C R N W Q V P n t v u MR MN MP HF) as HH.
 unfold branch,raise in HH|-*;cbn [rename_formula] in HH|-*;apply symmetry;exact HH.
Defined.

End ArithmeticNormalUniqueWeak.
