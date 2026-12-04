(** Weak-head and full normal-step targets agree inside EA, even at different finite carriers. The original source model is explicit because weak functionality depends on genuine original substitution. Bounded source-code induction discharges every clause; no deterministic-operation oracle is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticWeakNormalSyntax ArithmeticWeakNormalCases ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram.
Module ArithmeticWeakNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWeakNormalSyntax.ArithmeticWeakNormalSyntax.

Definition point_step G B C R N V Q n t d u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HP:derives G (before (property B N V Q) t))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof.
 eapply ArithmeticNormalStepProgram.cases;[|exact MQ|exact HS].
 split;[exact (ArithmeticWeakNormalCases.weak_branch G B C R N V Q n t d u v MR MN HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G PiNode true B R (Succ C) N V Q n t d u v MN MQ HP HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G PiNode false B R (Succ C) N V Q n t d u v MN MQ HP HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G LamNode true B R (Succ C) N V Q n t d u v MN MQ HP HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G LamNode false B R (Succ C) N V Q n t d u v MN MQ HP HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G AppNode true B R (Succ C) N V Q n t d u v MN MQ HP HW)|].
 split;[exact (ArithmeticWeakNormalCases.node_branch G AppNode false B R (Succ C) N V Q n t d u v MN MQ HP HW)|exact tt].
Defined.
Definition at_step G B C R N V Q t
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HP:derives G (before (property B N V Q) t)) : derives G (at_code B N V Q t).
Proof.
 pose proof (push 4 (Add B V) G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 4 (Add B V) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 4 (Add B V) G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 4 (Add B V) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 4 B) (up 4 C) (up 4 R) (up 4 N) (up 4 V) (up 4 Q) (Var 3) (up 4 t) (Var 2) (Var 1) (Var 0));[relax PR|relax PN|relax PQ|relax PP|apply under,here|apply here].
Defined.
Definition all_agree G B C R N V Q
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q)) : derives G (All (property B N V Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term C) (shift_term R) (shift_term N) (shift_term V) (shift_term Q) (Var 0));[apply under;exact PR|apply under;exact PN|apply under;exact PQ|].
 match goal with |-derives ?Ctx _=>refine (eq_rect _ (fun A=>derives Ctx A) _ _ (past_property B N V Q)) end;apply here.
Defined.
Definition agree G B C R N V Q n t d u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (HW:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.WeakTarget [n;t;d;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof. pose proof (all_elim G _ t (all_agree G B C R N V Q MR MN MQ)) as HA;rewrite property_inst in HA;exact (use_at G B N V Q n t d u v HA HW HS). Defined.

End ArithmeticWeakNormal.
