(** Compare an application weak step with a left normal step. The existing NonLambda guard rules out beta; the function clause consumes only weak/normal agreement at the strictly smaller function code. No model functionality is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakNormalSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram ArithmeticNormalStepShapes ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticWeakNormalLeft.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWeakNormalSyntax.ArithmeticWeakNormalSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition beta_branch G B R m N V Q n a b c d u
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HG:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.NonLambda [a])) :
 branch ArithmeticNormalizedProgram.target_beta G B R m N (Succ B)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) (Eq u (binary TApp c b)).
Proof.
 pose proof (push 7 B G _ MQ) as PM;unfold raise in PM;rewrite ArithmeticNormalStepProgram.model_rename in PM.
 pose proof (push 7 B G _ HG) as PG;unfold raise in PG;rewrite ArithmeticNormalStepProgram.fact_rename in PG;cbn [map rename_term] in PG.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_beta R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;binary TApp (binary TLam (Var 1) (Var 2)) (Var 3);binary SContract (Var 4) (Var 5);Var 6] [n;binary TApp a b;d;u] 1 eq_refl (here _ _)) as ES
 end.
 cbn [nth] in ES;unfold up in ES;rewrite binary_rename in ES.
 eapply ArithmeticNormalStepShapes.no_lambda;[apply under;exact PM|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PG];split;[apply symmetry;eapply binary_first;exact ES|exact tt].
Defined.
Definition function_branch G B R m N V Q n a b c d u
 (HU:derives G (at_code B N V Q a))
 (HS:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;a;c])) :
 branch ArithmeticNormalizedProgram.target_function G B R m N (Succ B)
 (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) (Eq u (binary TApp c b)).
Proof.
 pose proof (push 5 B G _ HU) as PU;unfold raise in PU;rewrite at_rename in PU.
 pose proof (push 5 B G _ HS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.fact_rename in PS;cbn [map rename_term] in PS.
 unfold branch,raise;cbn [rename_formula];rewrite binary_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;binary TApp a b;d;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;binary TApp a b;d;u] 1 eq_refl (here _ _)) as ES;
 pose proof (argument C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;binary TApp (Var 1) (Var 2);unary SAppLeft (Var 3);binary TApp (Var 4) (Var 2)] [n;binary TApp a b;d;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticNormalizedProgram.target_function R m N (Succ B) (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u]) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 cbn [nth] in EN,ES,EU;unfold up in ES;rewrite binary_rename in ES.
 match goal with |-derives ?C _=>assert (HE:derives C (Eq (Var 4) (up 5 c))) end.
 { eapply use_at;[apply under;exact PU| |apply under;exact PS].
   eapply ArithmeticFactTransport.transport;[|exact HW]. split;[exact EN|split;[eapply binary_first;exact ES|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]. }
 eapply transitivity;[apply symmetry;exact EU|apply binary_equal;[exact HE|eapply binary_second;exact ES]].
Defined.
Definition compare G B R m N V Q n a b c d u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HU:derives G (at_code B N V Q a))
 (HG:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.NonLambda [a]))
 (HS:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;a;c]))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;binary TApp a b;d;u])) : derives G (Eq u (binary TApp c b)).
Proof. eapply ArithmeticNormalizedFacts.cases;[|exact MN|exact HW];split;[exact (beta_branch G B R m N V Q n a b c d u MQ HG)|split;[exact (function_branch G B R m N V Q n a b c d u HU HS)|exact tt]]. Defined.

End ArithmeticWeakNormalLeft.
