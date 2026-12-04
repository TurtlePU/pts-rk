(** Non-lambda target shape reflects through every actual Standard path, including nonnormal targets. The application guard is derived from literal clauses; no atomic-normality premise is needed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardAtomicSource ArithmeticNormalStepProgram ArithmeticNormalStepShapes ArithmeticNormalStepConstructors ArithmeticHeadNonLambda ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardProgressBounds ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax ArithmeticHornProofs ArithmeticScopeConstructors.
Module ArithmeticStandardNonLambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardAtomicSource.ArithmeticStandardAtomicSource ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticHornProofs.ArithmeticHornProofs.
Definition node_branch G q B R m N H S Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HU:derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [u])) :
 branch (node_rule q) G B H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u)
 (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof.
 pose proof (push 9 B G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 9 B G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 9 B G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename,ArithmeticStandardProgressBounds.limit_rename in PQ.
 pose proof (push 9 B G _ HU) as PU;unfold raise in PU;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticStandardProgressBounds.limit_rename in PU;cbn [map] in PU.
 unfold branch;rewrite node_size;unfold raise;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticStandardProgressBounds.limit_rename;cbn [map].
 match goal with |-derives ?C _=>
 pose proof (argument C (node_rule q) H (Succ B) S (Succ B) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 1 ltac:(destruct q;reflexivity) (here _ _)) as HT;
 pose proof (argument C (node_rule q) H (Succ B) S (Succ B) Context [Var 0;Var 1;Add (Var 2) (Add (Var 3) (Var 4));binary (tag q) (Var 7) (Var 8)] [n;t;j;u] 3 ltac:(destruct q;reflexivity) (here _ _)) as HE;
 pose proof (external_premise C (node_rule q) H (Succ B) S (Succ B) (ArithmeticStandardProgram.query n t j u) 0 Context
 [Var 0;Var 1;Var 2;binary (tag q) (Var 5) (Var 6)] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HH
 end.
 rewrite node_size in HT,HE,HH;cbn [nth] in HT,HE.
 destruct q.
 - eapply ArithmeticFactTransport.transport with (xs:=[Var 1]);[split;[exact HT|exact tt]|].
   eapply (from_node _ false);[apply under;exact PN|apply under;exact PH|apply under;exact PQ|exact HH].
 - apply false_elim;eapply ArithmeticNormalStepShapes.no_lambda;[apply under;exact PQ|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact PU].
   split;[apply symmetry;exact HE|exact tt].
 - eapply ArithmeticFactTransport.transport with (xs:=[Var 1]);[split;[exact HT|exact tt]|].
   eapply (from_node _ true);[apply under;exact PN|apply under;exact PH|apply under;exact PQ|exact HH].
Defined.
Definition source G B R m N H S Q n t j u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MH:derives G (ArithmeticHeadPathProgram.model B N (Succ B) H))
 (MS:derives G (ArithmeticStandardProgram.model B H (Succ B) S))
 (MQ:derives G (ArithmeticNormalStepProgram.model (ArithmeticStandardProgressBounds.limit B) N (Succ B) Q))
 (HF:derives G (ArithmeticStandardProgram.fact B S n t j u))
 (HU:derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [u])) :
 derives G (ArithmeticNormalStepProgram.fact (ArithmeticStandardProgressBounds.limit B) Q ArithmeticNormalStepProgram.NonLambda [t]).
Proof. eapply ArithmeticStandardProgram.cases;[|exact MS|exact HF].
 split;[exact (leaf_branch G false B R m N H S Q n t j u MN MH MQ)|].
 split;[exact (leaf_branch G true B R m N H S Q n t j u MN MH MQ)|].
 split;[exact (node_branch G PiNode B R m N H S Q n t j u MN MH MQ HU)|].
 split;[exact (node_branch G LamNode B R m N H S Q n t j u MN MH MQ HU)|].
 split;[exact (node_branch G AppNode B R m N H S Q n t j u MN MH MQ HU)|exact tt].
Defined.

End ArithmeticStandardNonLambda.
