(** Every accepted normal step translates to the independent original seven-clause graph by bounded source-code induction. It uses actual normalized and normal-step certificates and the literal external Substitute relation. Equal-carrier translation needs no extra query-capacity premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStepBridgeBounds ArithmeticNormalOriginalSyntax ArithmeticNormalOriginalSteps ArithmeticOriginalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalStepProgram.
Module ArithmeticNormalOriginal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticNormalOriginalSyntax.ArithmeticNormalOriginalSyntax.

Definition point_step G B R m N V Q W U n t u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V Q W U) t))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) : derives G (ArithmeticOriginalStepProgram.fact W U n t u).
Proof.
 eapply ArithmeticNormalStepProgram.cases;[|exact MQ|exact HF].
 split;[exact (ArithmeticNormalOriginalSteps.weak_branch G B R m N V Q W U n t u MN MO HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G PiNode true B R m N V Q W U n t u MO HP HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G PiNode false B R m N V Q W U n t u MO HP HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G LamNode true B R m N V Q W U n t u MO HP HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G LamNode false B R m N V Q W U n t u MO HP HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G AppNode true B R m N V Q W U n t u MO HP HB)|].
 split;[exact (ArithmeticNormalOriginalSteps.node_branch G AppNode false B R m N V Q W U n t u MO HP HB)|exact tt].
Defined.
Definition at_step G B R m N V Q W U t
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HP:derives G (before (property V Q W U) t)) : derives G (at_code V Q W U t).
Proof.
 pose proof (push 2 V G _ MN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (push 2 V G _ MQ) as PQ;unfold raise in PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (push 2 V G _ MO) as PO;unfold raise in PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 pose proof (push 2 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;do 2 apply imp_intro.
 eapply (point_step _ (up 2 B) (up 2 R) (up 2 m) (up 2 N) (up 2 V) (up 2 Q) (up 2 W) (up 2 U) (Var 1) (up 2 t) (Var 0));[relax PN|relax PQ|relax PO|relax PP|apply under,here|apply here].
Defined.
Definition all_steps G B R m N V Q W U
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U)) : derives G (All (property V Q W U)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
 pose proof (renaming _ _ Datatypes.S MQ) as PQ;rewrite ArithmeticNormalStepProgram.model_rename in PQ.
 pose proof (renaming _ _ Datatypes.S MO) as PO;rewrite ArithmeticOriginalStepProgram.model_rename in PO.
 apply all_intro,imp_intro.
 eapply (at_step _ (shift_term B) (shift_term R) (shift_term m) (shift_term N) (shift_term V) (shift_term Q) (shift_term W) (shift_term U) (Var 0));[apply under;exact PN|apply under;exact PQ|apply under;exact PO|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V Q W U)) end;apply here.
Defined.
Definition translate G B R m N V Q W U n t u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (MO:derives G (ArithmeticOriginalStepProgram.model W R m U))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u]))
 (HB:derives G (Le (ArithmeticOriginalStepProgram.query n t u) W)) : derives G (ArithmeticOriginalStepProgram.fact W U n t u).
Proof. pose proof (all_elim G _ t (all_steps G B R m N V Q W U MN MQ MO)) as HA;rewrite property_inst in HA;exact (use_at G V Q W U n t u HA HF HB). Defined.
Definition same_carrier G B R m N V Q U n t u
 (MN:derives G (ArithmeticNormalizedFacts.model B R m N (Succ B)))
 (MQ:derives G (ArithmeticNormalStepProgram.model V N (Succ B) Q))
 (MO:derives G (ArithmeticOriginalStepProgram.model V R m U))
 (HF:derives G (ArithmeticNormalStepProgram.fact V Q ArithmeticNormalStepProgram.Step [n;t;u])) : derives G (ArithmeticOriginalStepProgram.fact V U n t u).
Proof. eapply translate;[exact MN|exact MQ|exact MO|exact HF|exact (ArithmeticStepBridgeBounds.normal_bound G V Q n t u HF)]. Defined.

End ArithmeticNormalOriginal.
