(** Bounded course-of-values induction constructs an actual normal-step digit history inside a supplied tower segment. Each positive step reduces the normalizing count by one. The universal result accepts arbitrary initial model codes; only recursive successor codes need the proved finite bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardIterationSyntax ArithmeticForwardIterationBounds ArithmeticForwardIterationPositive ArithmeticForwardReservoir ArithmeticForwardState ArithmeticConstructedForwardTransition ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticTowerSyntax ArithmeticTowerRowSyntax.
Module ArithmeticForwardIteration.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardIterationSyntax.ArithmeticForwardIterationSyntax.
Definition step G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h M b T Q n c) i))
 (HI:derives G (input h M b T n c i B R N H S t j u k r)) : derives G (ArithmeticNormalHistorySyntax.result M Q n u c i).
Proof.
 pose proof (ArithmeticConstructedForwardTransition.construct G B R N H S n t i c j u (and_left _ _ _ HI)) as HT.
 eapply or_elim;[exact HT| |].
 - eapply ArithmeticNormalHistoryConstructors.stopped;[apply here|apply under;exact (ArithmeticForwardIterationBounds.endpoint_bound G h M b T n c i B R N H S t j u k r HS HI)].
 - eapply (ArithmeticForwardIterationPositive.with_package _ h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r);[apply under;exact HS|apply under;exact HM|apply under;exact MQ|apply under;exact IH|apply under;exact HI|apply here].
Defined.
Definition at_step G h M b T R0 N0 H0 S0 Q n c i
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h M b T Q n c) i)) : derives G (at_code h M b T Q n c i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 10 (ArithmeticForwardReservoir.pool M) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 10 (ArithmeticForwardReservoir.pool M) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 10 (ArithmeticForwardReservoir.pool M) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 10 (ArithmeticForwardReservoir.pool M) G _ IH) as PIH;unfold raise in PIH;rewrite before_rename,property_rename in PIH;cbn [rename_term] in PIH.
 unfold at_code;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply (step _ (up 10 h) (up 10 M) (up 10 b) (up 10 T) (up 10 R0) (up 10 N0) (up 10 H0) (up 10 S0) (up 10 Q) (up 10 n) (up 10 c) (up 10 i) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PIH|apply here].
Defined.
Definition all_packages G h M b T R0 N0 H0 S0 Q n c
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q)) : derives G (All (property h M b T Q n c)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 apply all_intro,imp_intro;eapply (at_step _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term n) (shift_term c) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property h M b T Q n c)) end.
 apply here.
Defined.
Definition run G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HI:derives G (input h M b T n c i B R N H S t j u k r)) : derives G (ArithmeticNormalHistorySyntax.result M Q n u c i).
Proof. exact (step G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r HS HM MQ (all_before G (property h M b T Q n c) i (all_packages G h M b T R0 N0 H0 S0 Q n c HS HM MQ)) HI). Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 22 (Imp (ArithmeticTowerSyntax.segment (Var 21) (Var 20) (Var 19) (Var 18)) (Imp (ArithmeticStandardChainSyntax.common (Var 20) (Var 17) (Var 16) (Var 15) (Var 14)) (Imp (ArithmeticNormalStepProgram.model (Var 20) (Var 16) (Succ (Var 20)) (Var 13)) (Imp (input (Var 21) (Var 20) (Var 19) (Var 18) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (ArithmeticNormalHistorySyntax.result (Var 20) (Var 13) (Var 12) (Var 2) (Var 11) (Var 10)))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 22 apply all_intro;do 4 apply imp_intro;eapply (run _ (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.

End ArithmeticForwardIteration.
