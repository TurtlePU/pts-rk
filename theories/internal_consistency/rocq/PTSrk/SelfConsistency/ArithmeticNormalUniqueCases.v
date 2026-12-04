(** Constructor pruning reduces the second normal step to its weak and two matching child clauses. The first structural clause supplies actual child steps and guards; the induction prefix is restricted to the strictly smaller changed child. All queries and annotations remain literal. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalUniqueSyntax ArithmeticNormalUniqueNodes ArithmeticNormalUniqueWeak ArithmeticNormalStepProgram ArithmeticNormalStepExclusion ArithmeticNormalStepShapes ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardCongruenceSyntax ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticNormalUniqueCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalUniqueSyntax.ArithmeticNormalUniqueSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Lemma node_cases q : ArithmeticNormalStepShapes.step_cases (tag q)=
 [ArithmeticNormalStepProgram.weak_rule;ArithmeticNormalStepExclusion.node_rule q true;ArithmeticNormalStepExclusion.node_rule q false].
Proof. destruct q;reflexivity. Qed.
Definition compare_node G q side B C R N V P W Q n a b c v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HU:derives G (at_code V P W Q (ArithmeticStandardCongruenceSyntax.child side a b)))
 (HG:derives G (guard q side B N n a))
 (HC:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [ArithmeticStandardCongruenceSyntax.child_context q side n;ArithmeticStandardCongruenceSyntax.child side a b;c]))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;ArithmeticStandardCongruenceSyntax.output q side a b c]))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;v])) :
 derives G (Eq (ArithmeticStandardCongruenceSyntax.output q side a b c) v).
Proof.
 pose proof (ArithmeticNormalStepShapes.step_invert G (tag q) W N (Succ B) Q n _ v MQ HS) as HINV.
 rewrite node_cases in HINV;eapply run;[|exact HINV].
 split;[exact (ArithmeticNormalUniqueWeak.other_weak G B C R N V P W Q n (binary (tag q) a b) (ArithmeticStandardCongruenceSyntax.output q side a b c) v MR MN MP HF)|].
 split;[exact (ArithmeticNormalUniqueNodes.pair_branch G q side true B R (Succ C) N V P W Q n a b c v MN MP MQ HU HG HC)|].
 split;[exact (ArithmeticNormalUniqueNodes.pair_branch G q side false B R (Succ C) N V P W Q n a b c v MN MP MQ HU HG HC)|exact tt].
Defined.
Definition node_branch G q side B C R N V P W Q n t u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HP:derives G (before (property V P W Q) t))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v])) :
 branch (ArithmeticNormalStepExclusion.node_rule q side) G V N (Succ B) P (Succ V)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) (Eq u v).
Proof.
 pose proof (push 4 V G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 V G _ MP) as PM;unfold raise in PM;rewrite ArithmeticNormalStepProgram.model_rename in PM.
 pose proof (push 4 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 4 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 4 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticNormalStepProgram.fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (push 4 V G _ HS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.fact_rename in PS;cbn [map rename_term] in PS.
 unfold branch;rewrite ArithmeticNormalStepExclusion.node_size;unfold raise;cbn [rename_formula].
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) P (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 0 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EN;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) P (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 1 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as ES;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) P (Succ V) Context (ArithmeticNormalStepExclusion.node_arguments q side) [n;t;u] 2 (ArithmeticNormalStepExclusion.node_head q side) (here _ _)) as EU;
 pose proof (recursive_premise Ctx (ArithmeticNormalStepExclusion.node_rule q side) N (Succ B) P (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) 0 Context
 [ArithmeticNormalStepExclusion.child_context q side;ArithmeticNormalStepExclusion.child side;Var 3] ltac:(destruct side,q;cbn;lia) ltac:(destruct side,q;reflexivity) (here _ _)) as HC
 end.
 rewrite ArithmeticNormalStepExclusion.node_size in EN,ES,EU,HC;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in EN,ES,EU.
 eapply transitivity;[apply symmetry;exact EU|].
 eapply (compare_node _ q side (up 4 B) (up 4 C) (up 4 R) (up 4 N) (up 4 V) (up 4 P) (up 4 W) (up 4 Q) (Var 0) (Var 1) (Var 2) (Var 3) (up 4 v));[apply under;exact PR|apply under;exact PN|apply under;exact PM|apply under;exact PQ| | |exact HC| |].
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact ES|destruct side;[apply first_bound|apply second_bound]]].
 - destruct side;[apply eq_reflexivity|].
   match goal with |-derives ?Ctx _=>pose proof (external_premise Ctx (ArithmeticNormalStepProgram.right_rule q) N (Succ B) P (Succ V) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;t;u]) 0 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q))) [Var 0;Var 1] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HG end;rewrite ArithmeticNormalStepProgram.right_size in HG;exact HG.
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PF];split;[apply symmetry;exact EN|split;[apply symmetry;exact ES|split;[apply symmetry;exact EU|exact tt]]].
 - eapply ArithmeticFactTransport.transport;[|apply under;exact PS];split;[apply symmetry;exact EN|split;[apply symmetry;exact ES|split;[apply eq_reflexivity|exact tt]]].
Defined.

End ArithmeticNormalUniqueCases.
