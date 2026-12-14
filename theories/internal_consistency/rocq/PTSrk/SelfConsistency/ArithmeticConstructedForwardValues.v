(** Construct only the three progress models after public pullback. Reuse its retained certificates to align both continuations, without rebuilding its auxiliary model telescope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedForwardSyntax ArithmeticConstructedPullbackSyntax ArithmeticConstructedNormalStepInput ArithmeticConstructedProgressSyntax ArithmeticConstructedProgress ArithmeticForwardModels ArithmeticForwardStep ArithmeticStandardProgressSetup ArithmeticStandardProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram.
Module ArithmeticConstructedForwardValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedForwardSyntax.ArithmeticConstructedForwardSyntax.
Definition models G B R N H S X n t j u v i c U V Y R2 N2 H2 S2 T z K D Q
 (HI:derives G (ArithmeticConstructedNormalStepInput.inputs B R N H S X n t j u v))
 (HT:derives G (ArithmeticStandardProgram.fact B S n t i c))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c]))
 (HP:derives G (ArithmeticConstructedPullbackSyntax.point B n t j u v U V Y R2 N2 H2 S2 T z))
 (HQ:derives G (ArithmeticConstructedProgressSyntax.point B N n t i c K D Q))
: derives G (ArithmeticForwardModels.models B R N H S K D Q U V Y R2 N2 H2 S2).
Proof. unfold ArithmeticForwardModels.models.
 apply and_intro;[exact (ArithmeticConstructedNormalStepInput.original_model G B R N H S X n t j u v HI)|].
 apply and_intro.
 - unfold ArithmeticStandardProgressSetup.models.
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.normal_model G B R N H S X n t j u v HI)|].
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.head_model G B R N H S X n t j u v HI)|].
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.standard_model G B R N H S X n t j u v HI)|].
   apply and_intro;[eapply and_left;exact HQ|].
   apply and_intro;[eapply and_left;eapply and_right;exact HQ|].
   eapply and_left;eapply and_right;eapply and_right;exact HQ.
 - apply and_intro;[eapply and_left;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP|].
   apply and_intro;[eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP|].
   eapply and_left;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP.
Defined.
Definition finish G B R N H S X n t j u v i c U V Y R2 N2 H2 S2 T z K D Q
 (HI:derives G (ArithmeticConstructedNormalStepInput.inputs B R N H S X n t j u v))
 (HT:derives G (ArithmeticStandardProgram.fact B S n t i c))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c]))
 (HP:derives G (ArithmeticConstructedPullbackSyntax.point B n t j u v U V Y R2 N2 H2 S2 T z))
 (HQ:derives G (ArithmeticConstructedProgressSyntax.point B N n t i c K D Q))
: derives G (point B n t j u v i c U V Y R2 N2 H2 S2 T z).
Proof.
 eapply from_pullback;[exact HP|].
 eapply (ArithmeticForwardStep.transport G B R N H S K D Q U V Y R2 N2 H2 S2 n t u v c i j z);[exact (models G B R N H S X n t j u v i c U V Y R2 N2 H2 S2 T z K D Q HI HT HN HP HQ)|eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;eapply and_right;exact HP|exact HT|exact HN].
Defined.
Definition with_pullback G B R N H S X n t j u v i c U V Y R2 N2 H2 S2 T z
 (HI:derives G (ArithmeticConstructedNormalStepInput.inputs B R N H S X n t j u v))
 (HT:derives G (ArithmeticStandardProgram.fact B S n t i c))
 (HN:derives G (ArithmeticNormalizedFacts.fact N (Succ B) ArithmeticNormalizedProgram.Normal [n;c]))
 (HP:derives G (ArithmeticConstructedPullbackSyntax.point B n t j u v U V Y R2 N2 H2 S2 T z))
: derives G (point B n t j u v i c U V Y R2 N2 H2 S2 T z).
Proof.
 assert (HA:derives G (ArithmeticConstructedProgressSyntax.inputs B R (Succ B) N H S n t i c)).
 { unfold ArithmeticConstructedProgressSyntax.inputs.
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.normal_model G B R N H S X n t j u v HI)|].
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.head_model G B R N H S X n t j u v HI)|].
   apply and_intro;[exact (ArithmeticConstructedNormalStepInput.standard_model G B R N H S X n t j u v HI)|].
   apply and_intro;[exact HT|exact HN]. }
 pose proof (ArithmeticConstructedProgress.transport G B R (Succ B) N H S n t i c HA) as HC.
 pose proof (push 3 (ArithmeticConstructedProgressSyntax.storage B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticConstructedNormalStepInput.inputs_rename in PHI;cbn [rename_term] in PHI.
 pose proof (push 3 (ArithmeticConstructedProgressSyntax.storage B) G _ HT) as PHT;unfold raise in PHT;rewrite ArithmeticStandardProgram.fact_rename in PHT;cbn [rename_term] in PHT.
 pose proof (push 3 (ArithmeticConstructedProgressSyntax.storage B) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticNormalizedFacts.fact_rename in PHN;cbn [rename_term] in PHN.
 pose proof (push 3 (ArithmeticConstructedProgressSyntax.storage B) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticConstructedPullbackSyntax.point_rename in PHP;cbn [rename_term] in PHP.
 unfold ArithmeticConstructedProgressSyntax.package in HC;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC].
 unfold raise;rewrite point_rename.
 eapply (finish _ (up 3 B) (up 3 R) (up 3 N) (up 3 H) (up 3 S) (up 3 X) (up 3 n) (up 3 t) (up 3 j) (up 3 u) (up 3 v) (up 3 i) (up 3 c) (up 3 U) (up 3 V) (up 3 Y) (up 3 R2) (up 3 N2) (up 3 H2) (up 3 S2) (up 3 T) (up 3 z) (Var 2) (Var 1) (Var 0));[apply under;exact PHI|apply under;exact PHT|apply under;exact PHN|apply under;exact PHP|apply here].
Defined.

End ArithmeticConstructedForwardValues.
