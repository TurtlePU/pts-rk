(** Consume every actual digit history by bounded course-of-values induction, producing a counted Standard path in the supplied final carrier. Each successor is constructed; initial model-code bounds are not required. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryFoldSyntax ArithmeticHistoryFoldBounds ArithmeticHistoryFoldPositive ArithmeticHistoryStandardSyntax ArithmeticHistoryStandardBounds ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardBoundedPrefix ArithmeticForwardReservoir ArithmeticForwardIterationSyntax ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticNormalStepProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.
Module ArithmeticHistoryFold.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHistoryFoldSyntax.ArithmeticHistoryFoldSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution.
Definition stopped G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HE:derives G (Eq i Zero)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (ArithmeticHistoryFoldBounds.carrier_bound G h U b T M Q L n t i B R N H S j u k r HS HI) as HB.
 pose proof (ArithmeticHistoryStandardSyntax.models G B R N H S n t j u (state G h U b T M Q L n t i B R N H S j u k r HI)) as MN.
 assert (HC:derives G (ArithmeticStandardChainSyntax.covers U B B B B)) by (unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[exact HB|]);exact HB).
 eapply (ArithmeticStandardBoundedPrefix.introduce G U Sf n t c U j);[exact (ArithmeticHistoryFoldBounds.count_bound G h U b T M Q L n t i B R N H S j u k r HS HI)|].
 eapply (ArithmeticStandardBounds.transport G U Sf n t j u n t j c);[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity| |].
 - exact (ArithmeticNormalHistoryTraversal.finish G M L i u c HE (current_digit G h U b T M Q L n t i B R N H S j u k r HI) DC).
 - exact (ArithmeticStandardChainTransport.standard_fact G B B B B R N H S U Rf Nf Hf Sf n t j u MN HF HC (ArithmeticHistoryStandardSyntax.path G B R N H S n t j u (state G h U b T M Q L n t i B R N H S j u k r HI))).
Defined.
Definition positive G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r))
 (HP:derives G (BEx i (Eq (shift_term i) (Succ (Var 0))))) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticStandardChainSyntax.common_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S DC) as PDC;rewrite bounded_digit_rename,ArithmeticNormalHistorySyntax.width_rename in PDC;cbn [rename_term] in PDC.
 pose proof (renaming _ _ Datatypes.S IH) as PIH;rewrite before_rename,property_rename in PIH;cbn [rename_term] in PIH.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite input_rename in PHI;cbn [rename_term] in PHI.
 eapply ex_elim;[exact HP|];unfold shift_formula;rewrite ArithmeticStandardBoundedPrefix.result_rename.
 eapply (ArithmeticHistoryFoldPositive.advance _ (shift_term h) (shift_term U) (shift_term b) (shift_term T) (shift_term M) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term L) (shift_term n) (shift_term t) (shift_term c) (shift_term Sf) (shift_term i) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term j) (shift_term u) (shift_term k) (shift_term r) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PIH|apply under;exact PHI|eapply and_right;apply here].
Defined.
Definition step G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 eapply or_elim;[exact (ArithmeticNormalHistoryTraversal.split G i)| |].
 - eapply (stopped _ h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r);[apply under;exact HS|apply under;exact HM|apply under;exact MQ|apply under;exact HF|apply under;exact DC|apply under;exact HI|apply here].
 - eapply (positive _ h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r);[apply under;exact HS|apply under;exact HM|apply under;exact MQ|apply under;exact HF|apply under;exact DC|apply under;exact IH|apply under;exact HI|apply here].
Defined.
Definition at_step G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c))
 (IH:derives G (before (property h U b T M Q L n t c Sf) i)) : derives G (at_code h U b T M Q L n t c Sf i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ HF) as PHF;unfold raise in PHF;rewrite ArithmeticStandardChainSyntax.common_rename in PHF;cbn [rename_term] in PHF.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ DC) as PDC;unfold raise in PDC;rewrite bounded_digit_rename,ArithmeticNormalHistorySyntax.width_rename in PDC;cbn [rename_term] in PDC.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 9 (ArithmeticForwardReservoir.pool U) G _ IH) as PIH;unfold raise in PIH;rewrite before_rename,property_rename in PIH;cbn [rename_term] in PIH.
 unfold at_code;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro.
 eapply (step _ (up 9 h) (up 9 U) (up 9 b) (up 9 T) (up 9 M) (up 9 R0) (up 9 N0) (up 9 H0) (up 9 S0) (up 9 Q) (up 9 L) (up 9 n) (up 9 t) (up 9 c) (up 9 Rf) (up 9 Nf) (up 9 Hf) (up 9 Sf) (up 9 i) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PHF|apply under;exact PDC|apply under;exact PIH|apply here].
Defined.
Definition all_paths G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c)) : derives G (All (property h U b T M Q L n t c Sf)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term] in PHM.
 pose proof (renaming _ _ Datatypes.S MQ) as PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term] in PMQ.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticStandardChainSyntax.common_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S DC) as PDC;rewrite bounded_digit_rename,ArithmeticNormalHistorySyntax.width_rename in PDC;cbn [rename_term] in PDC.
 apply all_intro,imp_intro;eapply (at_step _ (shift_term h) (shift_term U) (shift_term b) (shift_term T) (shift_term M) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (shift_term Q) (shift_term L) (shift_term n) (shift_term t) (shift_term c) (shift_term Rf) (shift_term Nf) (shift_term Hf) (shift_term Sf) (Var 0));[apply under;exact PHS|apply under;exact PHM|apply under;exact PMQ|apply under;exact PHF|apply under;exact PDC|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property h U b T M Q L n t c Sf)) end;apply here.
Defined.
Definition run G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (DC:derives G (digitF L (ArithmeticNormalHistorySyntax.width M) Zero c))
 (HI:derives G (input h U b T M Q L n t i B R N H S j u k r)) : derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof. exact (step G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf i B R N H S j u k r HS HM MQ HF DC (ArithmeticForwardIterationSyntax.all_before G (property h U b T M Q L n t c Sf) i (all_paths G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf HS HM MQ HF DC)) HI). Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 28 (Imp (ArithmeticTowerSyntax.segment (Var 27) (Var 26) (Var 25) (Var 24)) (Imp (ArithmeticStandardChainSyntax.common (Var 23) (Var 22) (Var 21) (Var 20) (Var 19)) (Imp (ArithmeticNormalStepProgram.model (Var 23) (Var 21) (Succ (Var 23)) (Var 18)) (Imp (ArithmeticStandardChainSyntax.common (Var 26) (Var 13) (Var 12) (Var 11) (Var 10)) (Imp (digitF (Var 17) (ArithmeticNormalHistorySyntax.width (Var 23)) Zero (Var 14)) (Imp (input (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 18) (Var 17) (Var 16) (Var 15) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (ArithmeticStandardBoundedPrefix.result (Var 26) (Var 10) (Var 16) (Var 15) (Var 14) (Var 26)))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 28 apply all_intro;do 6 apply imp_intro;eapply (run _ (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[do 5 apply under;apply here|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|do 1 apply under;apply here|apply here]. Defined.

End ArithmeticHistoryFold.
