(** Deterministic normal-step alignment inside EA across arbitrary independently chosen finite carriers. Original substitution functionality, weak/normal agreement, constructor pruning and normal exclusion discharge bounded source induction. There is no assumed step-function or model-inclusion premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticNormalUniqueSyntax ArithmeticNormalUniqueCases ArithmeticNormalUniqueWeak ArithmeticNormalizedFacts ArithmeticNormalStepProgram.
Module ArithmeticNormalUnique.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalUniqueSyntax.ArithmeticNormalUniqueSyntax.
Definition point_step G B C R N V P W Q n t u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HP:derives G (before (property V P W Q) t))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof.
 eapply ArithmeticNormalStepProgram.cases;[|exact MP|exact HF].
 split;[exact (ArithmeticNormalUniqueWeak.weak_branch G B C R N V P W Q n t u v MR MN MQ HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G PiNode true B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G PiNode false B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G LamNode true B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G LamNode false B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G AppNode true B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|].
 split;[exact (ArithmeticNormalUniqueCases.node_branch G AppNode false B C R N V P W Q n t u v MR MN MP MQ HP HF HS)|exact tt].
Defined.
Definition at_step G B C R N V P W Q t
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HP:derives G (before (property V P W Q) t)) : derives G (at_code V P W Q t).
Proof.
 pose proof (push 3 (Add V W) G _ MR) as PR;unfold raise in PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (push 3 (Add V W) G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 3 (Add V W) G _ MP) as PM;unfold raise in PM;rewrite ArithmeticNormalStepProgram.model_rename in PM.
 pose proof (push 3 (Add V W) G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 3 (Add V W) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 3 B) (up 3 C) (up 3 R) (up 3 N) (up 3 V) (up 3 P) (up 3 W) (up 3 Q) (Var 2) (up 3 t) (Var 1) (Var 0));[relax PR|relax PN|relax PM|relax PQ|relax PP|apply under,here|apply here].
Defined.
Definition all_unique G B C R N V P W Q
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q)) : derives G (All (property V P W Q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite ArithmeticCheckerFacts.model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MP) as PM;rewrite ArithmeticNormalStepProgram.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term C) (shift_term R) (shift_term N) (shift_term V) (shift_term P) (shift_term W) (shift_term Q) (Var 0));[apply under;exact PR|apply under;exact PN|apply under;exact PM|apply under;exact PQ|].
 match goal with |-derives ?Ctx _=>refine (eq_rect _ (fun A=>derives Ctx A) _ _ (past_property V P W Q)) end;apply here.
Defined.
Definition unique G B C R N V P W Q n t u v
 (MR:derives G (ArithmeticCheckerFacts.model C R (Succ C)))
 (MN:derives G (ArithmeticNormalizedFacts.model B R (Succ C) N (Succ B)))
 (MP:derives G (ArithmeticNormalStepProgram.model V N (Succ B) P))
 (MQ:derives G (ArithmeticNormalStepProgram.model W N (Succ B) Q))
 (HF:derives G (ArithmeticNormalStepProgram.fact V P ArithmeticNormalStepProgram.Step [n;t;u]))
 (HS:derives G (ArithmeticNormalStepProgram.fact W Q ArithmeticNormalStepProgram.Step [n;t;v])) : derives G (Eq u v).
Proof. pose proof (all_elim G _ t (all_unique G B C R N V P W Q MR MN MP MQ)) as HA;rewrite property_inst in HA;exact (use_at G V P W Q n t u v HA HF HS). Defined.

Definition sentence:=ArithmeticQuantifierBlocks.alls 12
 (Imp (ArithmeticCheckerFacts.model (Var 10) (Var 9) (Succ (Var 10)))
 (Imp (ArithmeticNormalizedFacts.model (Var 11) (Var 9) (Succ (Var 10)) (Var 8) (Succ (Var 11)))
 (Imp (ArithmeticNormalStepProgram.model (Var 7) (Var 8) (Succ (Var 11)) (Var 6))
 (Imp (ArithmeticNormalStepProgram.model (Var 5) (Var 8) (Succ (Var 11)) (Var 4))
 (Imp (ArithmeticNormalStepProgram.fact (Var 7) (Var 6) ArithmeticNormalStepProgram.Step [Var 3;Var 2;Var 1])
 (Imp (ArithmeticNormalStepProgram.fact (Var 5) (Var 4) ArithmeticNormalStepProgram.Step [Var 3;Var 2;Var 0]) (Eq (Var 1) (Var 0)))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 12 apply all_intro;do 6 apply imp_intro.
 eapply (unique _ (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.

End ArithmeticNormalUnique.
