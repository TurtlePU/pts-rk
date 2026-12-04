(** The positive history fold consumes the actual preceding digit and step, standardizes it with constructed models, allocates the next tower row and invokes only the strictly smaller history index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryFoldSyntax ArithmeticHistoryFoldBounds ArithmeticHistoryStandardBounds ArithmeticHistoryStandardSyntax ArithmeticHistoryStandardExport ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticFixedTowerReserve ArithmeticForwardReservoir ArithmeticTermTowerBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticStandardChainSyntax ArithmeticNormalStepProgram ArithmeticStandardBoundedPrefix.
Module ArithmeticHistoryFoldPositive.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHistoryFoldSyntax.ArithmeticHistoryFoldSyntax ArithmeticHistoryStandardBounds.ArithmeticHistoryStandardBounds.
Definition finish G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a v R1 N1 H1 S1 d w
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i (Succ a)))
 (HN:derives G (ArithmeticNormalHistoryTraversal.next M Q n L a u v))
 (HP:derives G (ArithmeticHistoryStandardSyntax.point B n t v R1 N1 H1 S1 d))
 (BR:derives G (Le R1 (storage B)))
 (BN:derives G (Le N1 (storage B)))
 (BH:derives G (Le H1 (storage B)))
 (BS:derives G (Le S1 (storage B)))
 (HA:derives G (ArithmeticFixedTowerReserve.next fixed_height h U b T B k a w)) (HW:derives G (Le w U)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 assert (HAI:derives G (Le (Succ a) i)) by (eapply right_equality;[apply symmetry;exact HE|apply reflexive]).
 assert (NI:derives G (input h U b T M Q L n t a (target B) R1 N1 H1 S1 d v (ArithmeticFixedTowerReserve.jump fixed_height k) w)).
 { unfold input;apply and_intro;[exact HP|apply and_intro].
   - eapply transitive;[exact (history_bound G h U b T M Q L n t i B R N H S j u k r HI)|apply source_bound].
   - apply and_intro;[eapply and_left;exact HN|apply and_intro].
     + exact (ArithmeticNormalHistoryTraversal.shorten G M Q n L i a (transitive G a (Succ a) i (successor_right G a a (reflexive G a)) HAI) (history_rows G h U b T M Q L n t i B R N H S j u k r HI)).
     + eapply (ArithmeticFixedTowerReserve.lower fixed_height G h U b T (ArithmeticTermTowerBounds.iterate fixed_height B) (target B) (ArithmeticFixedTowerReserve.jump fixed_height k) w a);[eapply transitive;[apply extend_right|apply storage_tower]|exact HA]. }
 pose proof (prior_value G h U b T M Q L n t c Sf i a IH HAI) as IP.
 pose proof (ArithmeticHistoryFoldBounds.assignment_bounds G h U b T M Q L n t a (target B) R1 N1 H1 S1 d v (ArithmeticFixedTowerReserve.jump fixed_height k) w HS NI (ArithmeticHistoryFoldBounds.storage_to_pool G h U b T B k a w R1 HA HW BR) (ArithmeticHistoryFoldBounds.storage_to_pool G h U b T B k a w N1 HA HW BN) (ArithmeticHistoryFoldBounds.storage_to_pool G h U b T B k a w H1 HA HW BH) (ArithmeticHistoryFoldBounds.storage_to_pool G h U b T B k a w S1 HA HW BS)) as HB.
 exact (use_at G h U b T M Q L n t c Sf a (target B) R1 N1 H1 S1 d v (ArithmeticFixedTowerReserve.jump fixed_height k) w IP HB NI).
Defined.
Definition with_point G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a v R1 N1 H1 S1 d
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i (Succ a)))
 (HN:derives G (ArithmeticNormalHistoryTraversal.next M Q n L a u v))
 (HP:derives G (ArithmeticHistoryStandardSyntax.point B n t v R1 N1 H1 S1 d))
 (BR:derives G (Le R1 (storage B)))
 (BN:derives G (Le N1 (storage B)))
 (BH:derives G (Le H1 (storage B)))
 (BS:derives G (Le S1 (storage B))) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_formula rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_formula rename_term] in PIH.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite input_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite ArithmeticNormalHistoryTraversal.next_rename in PHN;cbn [rename_formula rename_term] in PHN.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite ArithmeticHistoryStandardSyntax.point_rename in PHP;cbn [rename_formula rename_term] in PHP.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR;cbn [rename_formula rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite storage_rename in PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_formula rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite storage_rename in PBS;cbn [rename_formula rename_term] in PBS.
 pose proof (ArithmeticFixedTowerReserve.allocate fixed_height G h U b T B k r i a HS (reserve G h U b T M Q L n t i B R N H S j u k r HI) HE) as EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticStandardBoundedPrefix.result_rename.
 eapply (finish _ (shift_term h) (shift_term U) (shift_term b) (shift_term T) (shift_term M) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term L) (shift_term n) (shift_term t) (shift_term c) (shift_term Sf) (shift_term i) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term j) (shift_term u) (shift_term k) (shift_term r) (shift_term a) (shift_term v) (shift_term R1) (shift_term N1) (shift_term H1) (shift_term S1) (shift_term d) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PIH|apply under;exact PHI|apply under;exact PHE|apply under;exact PHN|apply under;exact PHP|apply under;exact PBR|apply under;exact PBN|apply under;exact PBH|apply under;exact PBS|eapply and_right;apply here|eapply and_left;apply here].
Defined.
Definition with_package G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a v
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i (Succ a)))
 (HN:derives G (ArithmeticNormalHistoryTraversal.next M Q n L a u v))
 (HP:derives G (ArithmeticHistoryStandardSyntax.package B n t v)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_formula rename_term] in PMQ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ IH) as PIH;unfold raise in PIH;rewrite before_rename,property_rename in PIH;cbn [rename_formula rename_term] in PIH.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ HI) as PHI;unfold raise in PHI;rewrite input_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ HE) as PHE;unfold raise in PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 5 (storage B) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticNormalHistoryTraversal.next_rename in PHN;cbn [rename_formula rename_term] in PHN.
 unfold ArithmeticHistoryStandardSyntax.package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP];unfold raise;rewrite ArithmeticStandardBoundedPrefix.result_rename.
 eapply (with_point _ (up 5 h) (up 5 U) (up 5 b) (up 5 T) (up 5 M) (up 5 R0) (up 5 N0) (up 5 H0) (up 5 S0) (up 5 Q) (up 5 L) (up 5 n) (up 5 t) (up 5 c) (up 5 Sf) (up 5 i) (up 5 B) (up 5 R) (up 5 N) (up 5 H) (up 5 S) (up 5 j) (up 5 u) (up 5 k) (up 5 r) (up 5 a) (up 5 v) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PIH|apply under;exact PHI|apply under;exact PHE|apply under;exact PHN|apply here| | | |].
 - pose proof (variable_bound 5 (storage B) G 4 ltac:(lia)) as HB;unfold up in HB;rewrite storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 5 (storage B) G 3 ltac:(lia)) as HB;unfold up in HB;rewrite storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 5 (storage B) G 2 ltac:(lia)) as HB;unfold up in HB;rewrite storage_rename in HB;apply under;exact HB.
 - pose proof (variable_bound 5 (storage B) G 1 ltac:(lia)) as HB;unfold up in HB;rewrite storage_rename in HB;apply under;exact HB.
Defined.
Definition with_next G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a v
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i (Succ a)))
 (HN:derives G (ArithmeticNormalHistoryTraversal.next M Q n L a u v)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 eapply (with_package G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a v);[exact HS|exact HM|exact MQ|exact IH|exact HI|exact HE|exact HN|].
 exact (ArithmeticHistoryStandardExport.construct G M R0 N0 H0 S0 Q B R N H S n t j u v HM MQ (state G h U b T M Q L n t i B R N H S j u k r HI) (history_bound G h U b T M Q L n t i B R N H S j u k r HI) (and_right _ _ _ HN)).
Defined.
Definition advance G h U b T M R0 N0 H0 S0 Q L n t c Sf i B R N H S j u k r a
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i (Succ a))) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_formula rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_formula rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_formula rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_formula rename_term] in PIH.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite input_rename in PHI;cbn [rename_formula rename_term] in PHI.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;cbn [rename_formula rename_term] in PHE.
 pose proof (ArithmeticNormalHistoryTraversal.previous G M Q n L i a u HE (current_digit G h U b T M Q L n t i B R N H S j u k r HI) (history_rows G h U b T M Q L n t i B R N H S j u k r HI)) as EX;unfold ArithmeticNormalHistoryTraversal.result in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticStandardBoundedPrefix.result_rename.
 eapply (with_next _ (shift_term h) (shift_term U) (shift_term b) (shift_term T) (shift_term M) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term L) (shift_term n) (shift_term t) (shift_term c) (shift_term Sf) (shift_term i) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term j) (shift_term u) (shift_term k) (shift_term r) (shift_term a) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PIH|apply under;exact PHI|apply under;exact PHE|eapply and_right;apply here].
Defined.

End ArithmeticHistoryFoldPositive.
