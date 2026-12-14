(** All four pairs of child choices share one structural comparison. Equal choices use bounded agreement of the changed child. Opposite choices contradict the actual normal guard and the proved normal-step exclusion. Both finite models may have different carriers. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalUniqueSyntax ArithmeticNormalStepExclusion ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardCongruenceSyntax ArithmeticReadbackImageSyntax ArithmeticReadbackNodeCases ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticNormalUniqueNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalUniqueSyntax.ArithmeticNormalUniqueSyntax ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.

Definition pair_branch G q side other B R m N V P W Q n a b c v
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HU:derives G (at_code V P W Q (ArithmeticStandardCongruenceSyntax.child side a b)))
 (HG:derives G (guard q side B N n a))
 (HS:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [ArithmeticStandardCongruenceSyntax.child_context q side n;ArithmeticStandardCongruenceSyntax.child side a b;c])) :
 branch (ArithmeticNormalStepExclusion.node_rule q other) G W N (Succ B) Q (Succ W)
 (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;v])
 (Eq (ArithmeticStandardCongruenceSyntax.output q side a b c) v).
Proof.
 pose proof (push 4 W G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 W G _ MP) as PP;unfold raise in PP;rewrite ArithmeticNormalStepProgram.model_rename in PP.
 pose proof (push 4 W G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 4 W G _ HU) as PU;unfold raise in PU;rewrite at_rename,ArithmeticStandardCongruenceSyntax.child_rename in PU.
 pose proof (push 4 W G _ HG) as PG;unfold raise in PG;rewrite guard_rename in PG.
 pose proof (push 4 W G _ HS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.fact_rename in PS;cbn [map rename_term] in PS;rewrite ArithmeticStandardCongruenceSyntax.child_context_rename,ArithmeticStandardCongruenceSyntax.child_rename in PS.
 unfold branch;rewrite ArithmeticNormalStepExclusion.node_size;unfold raise;cbn [rename_formula];rewrite ArithmeticStandardCongruenceSyntax.output_rename.
 match goal with |-derives ?Ctx _=>
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q other) N (Succ B) Q (Succ W) Context (ArithmeticNormalStepExclusion.node_arguments q other) [n;binary (tag q) a b;v] 0 (ArithmeticNormalStepExclusion.node_head q other) (here _ _)) as EN;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q other) N (Succ B) Q (Succ W) Context (ArithmeticNormalStepExclusion.node_arguments q other) [n;binary (tag q) a b;v] 1 (ArithmeticNormalStepExclusion.node_head q other) (here _ _)) as ES;
 pose proof (argument Ctx (ArithmeticNormalStepExclusion.node_rule q other) N (Succ B) Q (Succ W) Context (ArithmeticNormalStepExclusion.node_arguments q other) [n;binary (tag q) a b;v] 2 (ArithmeticNormalStepExclusion.node_head q other) (here _ _)) as EU;
 pose proof (recursive_premise Ctx (ArithmeticNormalStepExclusion.node_rule q other) N (Succ B) Q (Succ W) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;v]) 0 Context
 [ArithmeticNormalStepExclusion.child_context q other;ArithmeticNormalStepExclusion.child other;Var 3] ltac:(destruct other,q;cbn;lia) ltac:(destruct other,q;reflexivity) (here _ _)) as HSTEP
 end.
 rewrite ArithmeticNormalStepExclusion.node_size in EN,ES,EU,HSTEP;cbn [ArithmeticNormalStepExclusion.node_arguments nth] in EN,ES,EU;unfold up in ES;rewrite binary_rename in ES.
 match goal with |-derives ?Ctx _=>assert (CH:derives Ctx (ArithmeticNormalStepProgram.fact (up 4 W) (up 4 Q) ArithmeticNormalStepProgram.Step [ArithmeticStandardCongruenceSyntax.child_context q other (up 4 n);ArithmeticStandardCongruenceSyntax.child other (up 4 a) (up 4 b);Var 3])) end.
 { eapply ArithmeticFactTransport.transport;[|exact HSTEP]. split;[destruct other;[exact EN|apply next_equal;exact EN]|split;[destruct other;[eapply binary_first;exact ES|eapply binary_second;exact ES]|split;[apply eq_reflexivity|exact tt]]]. }
 match goal with |-derives ?Ctx _=>assert (CG:derives Ctx (guard q other (up 4 B) (up 4 N) (up 4 n) (up 4 a))) end.
 { destruct other;[apply eq_reflexivity|].
   match goal with |-derives ?Ctx _=>pose proof (external_premise Ctx (ArithmeticNormalStepProgram.right_rule q) N (Succ B) Q (Succ W) (ArithmeticNormalStepProgram.query ArithmeticNormalStepProgram.Step [n;binary (tag q) a b;v]) 0 (ArithmeticNormalizedProgram.slot (ArithmeticReadbackImageSyntax.normal_op (ArithmeticReadbackNodeCases.first_normal q))) [Var 0;Var 1] ltac:(destruct q;cbn;lia) ltac:(destruct q;reflexivity) (here _ _)) as HGUARD end;rewrite ArithmeticNormalStepProgram.right_size in HGUARD.
   eapply ArithmeticFactTransport.transport;[|exact HGUARD]. split;[exact EN|split;[eapply binary_first;exact ES|exact tt]]. }
 destruct side,other.
 - eapply transitivity;[|exact EU]. apply binary_equal;[eapply use_at;[apply under;exact PU|apply under;exact PS|exact CH]|apply symmetry;eapply binary_second;exact ES].
 - apply false_elim;eapply ArithmeticNormalStepExclusion.no_step;[apply under;exact PN|apply under;exact PP| |apply under;exact PS].
   eapply normal_guard;[apply under;exact PN|exact CG].
 - apply false_elim;eapply ArithmeticNormalStepExclusion.no_step;[apply under;exact PN|apply under;exact PQ| |exact CH].
   eapply normal_guard;[apply under;exact PN|apply under;exact PG].
 - eapply transitivity;[|exact EU]. apply binary_equal;[apply symmetry;eapply binary_first;exact ES|eapply use_at;[apply under;exact PU|apply under;exact PS|exact CH]].
Defined.

End ArithmeticNormalUniqueNodes.
