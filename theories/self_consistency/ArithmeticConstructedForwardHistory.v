(** Construct the fixed output chain and normal-step graph internally, then run bounded supplied-tower iteration. The closed universal deduction retains source scope, a normal endpoint and the actual bounded digit history; no global model or history selector is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticConstructedForwardHistorySyntax ArithmeticForwardIteration ArithmeticForwardIterationSyntax ArithmeticForwardIterationBounds ArithmeticForwardState ArithmeticStandardChainSyntax ArithmeticCommonStandardChain ArithmeticNormalStepProgram ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticNormalHistorySyntax ArithmeticFiniteSetActions ArithmeticTowerSyntax ArithmeticTowerRowSyntax.
Module ArithmeticConstructedForwardHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticConstructedForwardHistorySyntax.ArithmeticConstructedForwardHistorySyntax.
Definition from_history G M R0 N0 H0 S0 Q n u c i
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HU:derives G (fact R0 (Succ M) Scope [n;u]))
 (HN:derives G (ArithmeticNormalizedFacts.fact N0 (Succ M) ArithmeticNormalizedProgram.Normal [n;c]))
 (BR:derives G (Le R0 (storage M)))
 (BN:derives G (Le N0 (storage M)))
 (BH:derives G (Le H0 (storage M)))
 (BS:derives G (Le S0 (storage M)))
 (BQ:derives G (Le Q (storage M)))
 (HH:derives G (ArithmeticNormalHistorySyntax.result M Q n u c i)) : derives G (package M n u c i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ MQ) as PMQ;unfold raise in PMQ;rewrite ArithmeticNormalStepProgram.model_rename in PMQ;cbn [rename_term map] in PMQ.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ HU) as PHU;unfold raise in PHU;rewrite fact_rename in PHU;cbn [rename_term map] in PHU.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticNormalizedFacts.fact_rename in PHN;cbn [rename_term map] in PHN.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ BR) as PBR;unfold raise in PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR;cbn [rename_term map] in PBR.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula] in PBN;rewrite storage_rename in PBN;cbn [rename_term map] in PBN.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ BH) as PBH;unfold raise in PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term map] in PBH.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ BS) as PBS;unfold raise in PBS;cbn [rename_formula] in PBS;rewrite storage_rename in PBS;cbn [rename_term map] in PBS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 (ArithmeticNormalHistorySyntax.storage M) G _ BQ) as PBQ;unfold raise in PBQ;cbn [rename_formula] in PBQ;rewrite storage_rename in PBQ;cbn [rename_term map] in PBQ.
 unfold ArithmeticNormalHistorySyntax.result in HH;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HH];unfold raise;rewrite package_rename.
 eapply (introduce _ (up 2 M) (up 2 n) (up 2 u) (up 2 c) (up 2 i) (up 2 R0) (up 2 N0) (up 2 H0) (up 2 S0) (up 2 Q) (Var 1) (Var 0));[apply under;exact PBR|apply under;exact PBN|apply under;exact PBH|apply under;exact PBS|apply under;exact PBQ|].
 unfold point;apply and_intro;[apply under;exact PHM|apply and_intro;[apply under;exact PMQ|apply and_intro;[apply under;exact PHU|apply and_intro;[apply under;exact PHN|apply here]]]].
Defined.
Definition with_models G h M b T n c i B R N H S t j u k r R0 N0 H0 S0 Q
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HI:derives G (ArithmeticForwardIterationSyntax.input h M b T n c i B R N H S t j u k r))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (BR:derives G (Le R0 (storage M)))
 (BN:derives G (Le N0 (storage M)))
 (BH:derives G (Le H0 (storage M)))
 (BS:derives G (Le S0 (storage M)))
 (BQ:derives G (Le Q (storage M))) : derives G (package M n u c i).
Proof.
 pose proof (ArithmeticForwardIterationBounds.carrier_bound G h M b T n c i B R N H S t j u k r HS HI) as HB.
 assert (HC:derives G (ArithmeticStandardChainSyntax.covers M B B B B)) by (unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[exact HB|]);exact HB).
 pose proof (ArithmeticForwardState.transport G B R N H S n t i c j u M R0 N0 H0 S0 (and_left _ _ _ HI) HM HC) as HN.
 eapply (from_history G M R0 N0 H0 S0 Q n u c i);[exact HM|exact MQ|exact (ArithmeticForwardState.scope G M R0 N0 H0 S0 n t i c j u HN)|exact (ArithmeticForwardState.normal_target G M R0 N0 H0 S0 n t i c j u HN)|exact BR|exact BN|exact BH|exact BS|exact BQ|].
 exact (ArithmeticForwardIteration.run G h M b T R0 N0 H0 S0 Q n c i B R N H S t j u k r HS HM MQ HI).
Defined.
Definition with_common G h M b T n c i B R N H S t j u k r R0 N0 H0 S0
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HI:derives G (ArithmeticForwardIterationSyntax.input h M b T n c i B R N H S t j u k r))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (BR:derives G (Le R0 (storage M)))
 (BN:derives G (Le N0 (storage M)))
 (BH:derives G (Le H0 (storage M)))
 (BS:derives G (Le S0 (storage M))) : derives G (package M n u c i).
Proof.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term map] in PHS.
 pose proof (renaming _ _ Datatypes.S HI) as PHI;rewrite ArithmeticForwardIterationSyntax.input_rename in PHI;cbn [rename_term map] in PHI.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM;cbn [rename_term map] in PHM.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite storage_rename in PBR;cbn [rename_term map] in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite storage_rename in PBN;cbn [rename_term map] in PBN.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite storage_rename in PBH;cbn [rename_term map] in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite storage_rename in PBS;cbn [rename_term map] in PBS.
 eapply ex_elim;[exact (ArithmeticNormalStepProgram.exists_model G M N0 (Succ M))|];unfold shift_formula;rewrite package_rename.
 eapply (with_models _ (shift_term h) (shift_term M) (shift_term b) (shift_term T) (shift_term n) (shift_term c) (shift_term i) (shift_term B) (shift_term R) (shift_term N) (shift_term H) (shift_term S) (shift_term t) (shift_term j) (shift_term u) (shift_term k) (shift_term r) (shift_term R0) (shift_term N0) (shift_term H0) (shift_term S0) (Var 0));[apply under;exact PHS|apply under;exact PHI|apply under;exact PHM|eapply and_right;apply here|apply under;exact PBR|apply under;exact PBN|apply under;exact PBH|apply under;exact PBS|].
 eapply transitive;[eapply and_left;apply here|apply extend_right].
Defined.
Definition construct G h M b T n c i B R N H S t j u k r
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HI:derives G (ArithmeticForwardIterationSyntax.input h M b T n c i B R N H S t j u k r)) : derives G (package M n u c i).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticForwardIterationSyntax.input_rename in PHI.
 pose proof (ArithmeticCommonStandardChain.construct G M) as EX;unfold ArithmeticCommonStandardChain.package in EX;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite package_rename.
 eapply (with_common _ (up 4 h) (up 4 M) (up 4 b) (up 4 T) (up 4 n) (up 4 c) (up 4 i) (up 4 B) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (up 4 t) (up 4 j) (up 4 u) (up 4 k) (up 4 r) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHI|apply here| | | |].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G 3 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_right].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G 2 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_right].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G 1 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_right].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ M)) G 0 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_right].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 17 (Imp (ArithmeticTowerSyntax.segment (Var 16) (Var 15) (Var 14) (Var 13)) (Imp (ArithmeticForwardIterationSyntax.input (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)) (package (Var 15) (Var 12) (Var 2) (Var 11) (Var 10)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 17 apply all_intro;do 2 apply imp_intro;eapply (construct _ (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under,here|apply here]. Defined.

End ArithmeticConstructedForwardHistory.
