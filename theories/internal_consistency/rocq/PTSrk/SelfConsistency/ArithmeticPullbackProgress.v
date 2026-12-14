(** Align pullback source steps with genuine Standard progress across the two model telescopes. The normalizing path loses exactly one count; a stopped normal source is internally incompatible with the supplied step. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardDecreaseSyntax ArithmeticForwardModels ArithmeticPullbackBounds ArithmeticStandardProgressSetup ArithmeticStandardProgressBounds ArithmeticStandardProgress ArithmeticStandardProgressSyntax ArithmeticNormalUnique ArithmeticNormalStepExclusion ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticPositiveMonotonicity.
Module ArithmeticPullbackProgress.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardDecreaseSyntax.ArithmeticForwardDecreaseSyntax.
Definition normal_target G B R N H S K D Q U V Y R2 N2 H2 S2 n c (HM:derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2)) (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c])) : derives G (ArithmeticNormalizedFacts.fact V (Succ (ArithmeticPullbackBounds.limit B)) ArithmeticNormalizedProgram.Normal [n;c]).
Proof.
 pose proof (ArithmeticForwardModels.progress G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MP.
 pose proof (ArithmeticForwardModels.original G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MR.
 pose proof (ArithmeticForwardModels.output_step G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MY.
 apply and_intro;[eapply transitive;[eapply and_left;exact HN|apply successor_monotone;apply ArithmeticPullbackBounds.source_limit]|].
 eapply ArithmeticPositiveMonotonicity.use_included;[exact (ArithmeticForwardModels.normal_included G B R N H S K D Q U V Y R2 N2 H2 S2 HM)|eapply and_left;exact HN|eapply and_right;exact HN].
Defined.
Definition stopped G B R N H S K D Q U V Y R2 N2 H2 S2 n t s c (HM:derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2)) (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c])) (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Y ArithmeticNormalStepProgram.Step [n;t;s])) (HE:derives G (Eq t c)) : derives G Bot.
Proof.
 pose proof (ArithmeticForwardModels.progress G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MP.
 pose proof (ArithmeticForwardModels.original G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MR.
 pose proof (ArithmeticForwardModels.output_step G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MY.
 eapply (ArithmeticNormalStepExclusion.no_step G (ArithmeticPullbackBounds.limit B) U (Succ (ArithmeticPullbackBounds.limit B)) V (ArithmeticPullbackBounds.limit B) Y n t s);[exact (ArithmeticForwardModels.step_normal G B R N H S K D Q U V Y R2 N2 H2 S2 HM)|exact MY| |exact HS].
 eapply ArithmeticFactTransport.transport;[|exact (normal_target G B R N H S K D Q U V Y R2 N2 H2 S2 n c HM HN)];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
Defined.
Definition value G B R N H S K D Q U V Y R2 N2 H2 S2 n t s j c w a (HM:derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2)) (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Y ArithmeticNormalStepProgram.Step [n;t;s]))
 (HP:derives G (ArithmeticStandardProgressSyntax.step_point B D Q n t j c w a)) : derives G (result B S2 n s j c).
Proof.
 pose proof (ArithmeticForwardModels.progress G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MP.
 pose proof (ArithmeticForwardModels.original G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MR.
 pose proof (ArithmeticForwardModels.output_step G B R N H S K D Q U V Y R2 N2 H2 S2 HM) as MY.
 pose proof (and_left _ _ _ HP) as HJ.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HSTEP.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HCONT.
 pose proof (ArithmeticForwardModels.step_export G B R N H S K D Q U V Y R2 N2 H2 S2 n t w HM HSTEP) as HW.
 pose proof (ArithmeticNormalUnique.unique G (ArithmeticPullbackBounds.limit B) (ArithmeticPullbackBounds.limit B) U V (ArithmeticPullbackBounds.limit B) Y (ArithmeticPullbackBounds.limit B) Y n t w s (ArithmeticForwardModels.step_original G B R N H S K D Q U V Y R2 N2 H2 S2 HM) (ArithmeticForwardModels.step_normal G B R N H S K D Q U V Y R2 N2 H2 S2 HM) MY MY HW HS) as EQ.
 eapply (introduce G B S2 n s j c a);unfold point;apply and_intro;[exact HJ|].
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|exact EQ|apply eq_reflexivity|apply eq_reflexivity|].
 exact (ArithmeticForwardModels.standard_export G B R N H S K D Q U V Y R2 N2 H2 S2 n w a c HM HCONT).
Defined.
Definition positive G B R N H S K D Q U V Y R2 N2 H2 S2 n t s j c (HM:derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2)) (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Y ArithmeticNormalStepProgram.Step [n;t;s]))
 (HP:derives G (ArithmeticStandardProgressSyntax.positive B D Q n t j c)) : derives G (result B S2 n s j c).
Proof.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HM) as PM;unfold raise in PM;rewrite ArithmeticForwardModels.models_rename in PM.
 pose proof (push 2 (ArithmeticStandardProgressBounds.limit B) G _ HS) as PS;unfold raise in PS;rewrite ArithmeticNormalStepProgram.fact_rename,ArithmeticPullbackBounds.limit_rename in PS.
 unfold ArithmeticStandardProgressSyntax.positive in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite result_rename.
 eapply (value _ (up 2 B) (up 2 R) (up 2 N) (up 2 H) (up 2 S) (up 2 K) (up 2 D) (up 2 Q) (up 2 U) (up 2 V) (up 2 Y) (up 2 R2) (up 2 N2) (up 2 H2) (up 2 S2) (up 2 n) (up 2 t) (up 2 s) (up 2 j) (up 2 c) (Var 1) (Var 0));[apply under;exact PM|apply under;exact PS|apply here].
Defined.
Definition transport G B R N H S K D Q U V Y R2 N2 H2 S2 n t s j c (HM:derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2)) (HS:derives G (ArithmeticNormalStepProgram.fact (ArithmeticPullbackBounds.limit B) Y ArithmeticNormalStepProgram.Step [n;t;s]))
 (HT:derives G (ArithmeticStandardProgram.fact B S n t j c)) (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c])) : derives G (result B S2 n s j c).
Proof.
 eapply or_elim;[exact (ArithmeticStandardProgress.progress G B R (Succ B) N H S K D Q n t j c (ArithmeticForwardModels.progress G B R N H S K D Q U V Y R2 N2 H2 S2 HM) HT HN)| |].
 - apply false_elim;eapply (stopped _ B R N H S K D Q U V Y R2 N2 H2 S2 n t s c);[apply under;exact HM|apply under;exact HN|apply under;exact HS|eapply and_left;apply here].
 - eapply (positive _ B R N H S K D Q U V Y R2 N2 H2 S2 n t s j c);[apply under;exact HM|apply under;exact HS|apply here].
Defined.

End ArithmeticPullbackProgress.
