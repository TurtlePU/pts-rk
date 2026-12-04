(** The positive course-of-values case: allocate the next supplied tower digit, invoke only the strictly smaller count on the bounded successor state, export its actual target step, and append the predecessor to the resulting literal digit history. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticForwardIterationSyntax ArithmeticForwardIterationBounds ArithmeticForwardReservoir ArithmeticForwardTransitionBounds ArithmeticForwardTransitionSyntax ArithmeticNormalHistorySyntax ArithmeticNormalHistoryConstructors ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticTowerSyntax ArithmeticTowerRowSyntax.
Module ArithmeticForwardIterationPositive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticForwardIterationSyntax.ArithmeticForwardIterationSyntax.
Definition finish G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r R1 N1 H1 S1 X s v a d w
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h M b T Q n c) i))
 (HI:derives G (input h M b T n c i B R N H S t j u k r))
 (HP:derives G (ArithmeticForwardTransitionSyntax.point B n t i c u R1 N1 H1 S1 X s v a d))
 (BR:derives G (Le R1 (ArithmeticForwardTransitionBounds.storage B)))
 (BN:derives G (Le N1 (ArithmeticForwardTransitionBounds.storage B)))
 (BH:derives G (Le H1 (ArithmeticForwardTransitionBounds.storage B)))
 (BS:derives G (Le S1 (ArithmeticForwardTransitionBounds.storage B)))
 (HA:derives G (ArithmeticForwardReservoir.allocated h M b T B k a w)) (HW:derives G (Le w M)) : derives G (ArithmeticNormalHistorySyntax.result M Q n u c i).
Proof.
 pose proof (ArithmeticForwardTransitionSyntax.decrease G B n t i c u R1 N1 H1 S1 X s v a d HP) as HE.
 assert (HN:derives G (input h M b T n c a (ArithmeticForwardTransitionBounds.target B) R1 N1 H1 S1 s d v (ArithmeticForwardReservoir.jump k) w)) by (apply and_intro;[exact (ArithmeticForwardTransitionSyntax.state G B n t i c u R1 N1 H1 S1 X s v a d HP)|eapply and_left;exact HA]).
 pose proof (and_right _ _ _ HA) as HC.
 assert (HL:derives G (Le (Succ a) i)) by (eapply right_equality;[apply symmetry;exact HE|apply reflexive]).
 pose proof (prior_value G h M b T Q n c i a IH HL) as IP.
 pose proof (ArithmeticForwardIterationBounds.assignment_bounds G h M b T n c a (ArithmeticForwardTransitionBounds.target B) R1 N1 H1 S1 s d v (ArithmeticForwardReservoir.jump k) w HS HN (ArithmeticForwardIterationBounds.storage_to_pool G B M w R1 HC HW BR) (ArithmeticForwardIterationBounds.storage_to_pool G B M w N1 HC HW BN) (ArithmeticForwardIterationBounds.storage_to_pool G B M w H1 HC HW BH) (ArithmeticForwardIterationBounds.storage_to_pool G B M w S1 HC HW BS)) as HB.
 pose proof (use_at G h M b T Q n c a (ArithmeticForwardTransitionBounds.target B) R1 N1 H1 S1 s d v (ArithmeticForwardReservoir.jump k) w IP HB HN) as HH.
 eapply ArithmeticNormalHistoryConstructors.prepend;[exact (ArithmeticForwardIterationBounds.count_bound G h M b T n c i B R N H S t j u k r HS HI)|exact HE| |exact HH].
 eapply (ArithmeticForwardIterationBounds.export_step G M R0 N0 H0 S0 Q B n t i c u R1 N1 H1 S1 X s v a d);[exact HM|exact MQ|exact HP|exact (ArithmeticForwardIterationBounds.carrier_bound G h M b T n c a (ArithmeticForwardTransitionBounds.target B) R1 N1 H1 S1 s d v (ArithmeticForwardReservoir.jump k) w HS HN)].
Defined.
Definition with_point G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r R1 N1 H1 S1 X s v a d
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h M b T Q n c) i))
 (HI:derives G (input h M b T n c i B R N H S t j u k r))
 (HP:derives G (ArithmeticForwardTransitionSyntax.point B n t i c u R1 N1 H1 S1 X s v a d))
 (BR:derives G (Le R1 (ArithmeticForwardTransitionBounds.storage B)))
 (BN:derives G (Le N1 (ArithmeticForwardTransitionBounds.storage B)))
 (BH:derives G (Le H1 (ArithmeticForwardTransitionBounds.storage B)))
 (BS:derives G (Le S1 (ArithmeticForwardTransitionBounds.storage B))) : derives G (ArithmeticNormalHistorySyntax.result M Q n u c i).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_term] in PIH.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite input_rename in PHI;cbn [rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticForwardTransitionSyntax.point_rename in PHP;cbn [rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite ArithmeticForwardTransitionBounds.storage_rename in PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite ArithmeticForwardTransitionBounds.storage_rename in PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite ArithmeticForwardTransitionBounds.storage_rename in PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite ArithmeticForwardTransitionBounds.storage_rename in PBS;cbn [rename_term] in PBS.
 pose proof (ArithmeticForwardReservoir.allocate G h M b T B k r i a HS (and_right _ _ _ HI) (ArithmeticForwardTransitionSyntax.decrease G B n t i c u R1 N1 H1 S1 X s v a d HP)) as EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticNormalHistorySyntax.result_rename.
 eapply (finish _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term n) (shift_term c) (shift_term i) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term t) (shift_term j) (shift_term u) (shift_term k) (shift_term r) (shift_term R1) (shift_term N1) (shift_term H1) (shift_term S1) (shift_term X) (shift_term s) (shift_term v) (shift_term a) (shift_term d) (Var 0)).
 - apply under;exact PHS.
 - apply under;exact PHM.
 - apply under;exact PMQ.
 - apply under;exact PIH.
 - apply under;exact PHI.
 - apply under;exact PHP.
 - apply under;exact PBR.
 - apply under;exact PBN.
 - apply under;exact PBH.
 - apply under;exact PBS.
 - eapply and_right;apply here.
 - eapply and_left;apply here.
Defined.
Definition with_package G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h M b T Q n c) i))
 (HI:derives G (input h M b T n c i B R N H S t j u k r))
 (HP:derives G (ArithmeticForwardTransitionSyntax.package B n t i c u)) : derives G (ArithmeticNormalHistorySyntax.result M Q n u c i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardTransitionBounds.storage B) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardTransitionBounds.storage B) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardTransitionBounds.storage B) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardTransitionBounds.storage B) G _ IH) as PIH;unfold raise in PIH;rewrite before_rename,property_rename in PIH;cbn [rename_term] in PIH.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardTransitionBounds.storage B) G _ HI) as PHI;unfold raise in PHI;rewrite input_rename in PHI;cbn [rename_term] in PHI.
 unfold ArithmeticForwardTransitionSyntax.package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP];unfold raise;rewrite ArithmeticNormalHistorySyntax.result_rename.
 eapply (with_point _ (up 9 h) (up 9 M) (up 9 b) (up 9 T) (up 9 R0) (up 9 N0) (up 9 H0) (up 9 S0) (up 9 Q) (up 9 n) (up 9 c) (up 9 i) (up 9 B) (up 9 R) (up 9 N) (up 9 H) (up 9 S) (up 9 t) (up 9 j) (up 9 u) (up 9 k) (up 9 r) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact PHS.
 - apply under;exact PHM.
 - apply under;exact PMQ.
 - apply under;exact PIH.
 - apply under;exact PHI.
 - apply here.
 - pose proof (variable_bound 9 (ArithmeticForwardTransitionBounds.storage B) G 8 ltac:(lia)) as HB;unfold up in HB;rewrite ArithmeticForwardTransitionBounds.storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 9 (ArithmeticForwardTransitionBounds.storage B) G 7 ltac:(lia)) as HB;unfold up in HB;rewrite ArithmeticForwardTransitionBounds.storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 9 (ArithmeticForwardTransitionBounds.storage B) G 6 ltac:(lia)) as HB;unfold up in HB;rewrite ArithmeticForwardTransitionBounds.storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 9 (ArithmeticForwardTransitionBounds.storage B) G 5 ltac:(lia)) as HB;unfold up in HB;rewrite ArithmeticForwardTransitionBounds.storage_rename in HB;apply under;exact HB.
Defined.

End ArithmeticForwardIterationPositive.
