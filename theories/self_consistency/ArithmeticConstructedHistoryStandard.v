(** Construct Standard identity and all final common models, then consume the actual bounded forward history. The normal endpoint is exported into the output chain; only literal history and supplied tower/reserve certificates are inputs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart ArithmeticHistoryStandardOutput ArithmeticConstructedForwardHistorySyntax ArithmeticFixedTowerReserve ArithmeticForwardReservoir ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticStandardChainSyntax ArithmeticStandardChainTransport ArithmeticCommonStandardChain ArithmeticStandardBoundedPrefix ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticFiniteSetActions.
Module ArithmeticConstructedHistoryStandard.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHistoryStandardBounds.ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart.ArithmeticHistoryStandardStart.
Definition with_models G h U b T M n t c i k r R0 N0 H0 S0 Q l L R N H S Rf Nf Hf Sf
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HP:derives G (ArithmeticConstructedForwardHistorySyntax.point M n t c i R0 N0 H0 S0 Q l L))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T (start M) k r i))
 (HN:derives G (ArithmeticStandardChainSyntax.common (start M) R N H S))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf))
 (BR:derives G (Le Rf (ArithmeticForwardReservoir.pool U)))
 (BN:derives G (Le Nf (ArithmeticForwardReservoir.pool U)))
 (BH:derives G (Le Hf (ArithmeticForwardReservoir.pool U)))
 (BS:derives G (Le Sf (ArithmeticForwardReservoir.pool U))) : derives G (ArithmeticHistoryStandardOutput.package U n t c).
Proof.
 pose proof (and_left _ _ _ HP) as HM.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as MQ.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HP))) as HT.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as NC.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))) as HH.
 pose proof (ArithmeticHistoryStandardStart.run G h U b T M R0 N0 H0 S0 Q n t c i l L k r R N H S Rf Nf Hf Sf HS HM MQ HT HH HR HN HF) as EX.
 assert (HB:derives G (Le M U)) by (eapply transitive;[apply start_cover|exact (ArithmeticFixedTowerReserve.source_bound fixed_height G h U b T (start M) k r i HS HR)]).
 assert (HC:derives G (ArithmeticStandardChainSyntax.covers U M M M M)) by (unfold ArithmeticStandardChainSyntax.covers;do 3 (apply and_intro;[exact HB|]);exact HB).
 pose proof (ArithmeticStandardChainTransport.normal_fact G M M M M R0 N0 H0 S0 U Rf Nf Hf Sf ArithmeticNormalizedProgram.Normal [n;c] HM HF HC NC) as NF.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticStandardChainSyntax.common_rename in PHF;cbn [rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S BR) as PBR;cbn [rename_formula] in PBR;rewrite ArithmeticForwardReservoir.pool_rename in PBR;cbn [rename_term] in PBR.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula] in PBN;rewrite ArithmeticForwardReservoir.pool_rename in PBN;cbn [rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BH) as PBH;cbn [rename_formula] in PBH;rewrite ArithmeticForwardReservoir.pool_rename in PBH;cbn [rename_term] in PBH.
 pose proof (renaming _ _ Datatypes.S BS) as PBS;cbn [rename_formula] in PBS;rewrite ArithmeticForwardReservoir.pool_rename in PBS;cbn [rename_term] in PBS.
 pose proof (renaming _ _ Datatypes.S NF) as PNF;rewrite ArithmeticNormalizedFacts.fact_rename in PNF;cbn [rename_term map] in PNF.
 unfold ArithmeticStandardBoundedPrefix.result in EX;eapply ex_elim;[exact EX|];unfold shift_formula;rewrite ArithmeticHistoryStandardOutput.package_rename.
 eapply (ArithmeticHistoryStandardOutput.introduce _ (shift_term U) (shift_term n) (shift_term t) (shift_term c) (shift_term Rf) (shift_term Nf) (shift_term Hf) (shift_term Sf) (Var 0));[apply under;exact PBR|apply under;exact PBN|apply under;exact PBH|apply under;exact PBS|].
 unfold ArithmeticHistoryStandardOutput.point;apply and_intro;[apply under;exact PHF|apply and_intro;[eapply and_right;apply here|apply under;exact PNF]].
Defined.
Definition with_start G h U b T M n t c i k r R0 N0 H0 S0 Q l L R N H S
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HP:derives G (ArithmeticConstructedForwardHistorySyntax.point M n t c i R0 N0 H0 S0 Q l L))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T (start M) k r i))
 (HN:derives G (ArithmeticStandardChainSyntax.common (start M) R N H S)) : derives G (ArithmeticHistoryStandardOutput.package U n t c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticConstructedForwardHistorySyntax.point_rename in PHP;cbn [rename_term] in PHP.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G _ HR) as PHR;unfold raise in PHR;rewrite ArithmeticFixedTowerReserve.reservoir_rename,start_rename in PHR;cbn [rename_term] in PHR.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G _ HN) as PHN;unfold raise in PHN;rewrite ArithmeticStandardChainSyntax.common_rename,start_rename in PHN;cbn [rename_term] in PHN.
 pose proof (ArithmeticCommonStandardChain.construct G U) as EX;unfold ArithmeticCommonStandardChain.package in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite ArithmeticHistoryStandardOutput.package_rename.
 eapply (with_models _ (up 4 h) (up 4 U) (up 4 b) (up 4 T) (up 4 M) (up 4 n) (up 4 t) (up 4 c) (up 4 i) (up 4 k) (up 4 r) (up 4 R0) (up 4 N0) (up 4 H0) (up 4 S0) (up 4 Q) (up 4 l) (up 4 L) (up 4 R) (up 4 N) (up 4 H) (up 4 S) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHP|apply under;exact PHR|apply under;exact PHN|apply here| | | |].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G 3 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G 2 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G 1 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_left].
 - pose proof (variable_bound 4 (ArithmeticFiniteSetActions.capacity (Succ U)) G 0 ltac:(lia)) as HB;unfold up,ArithmeticFiniteSetActions.capacity in HB;cbn [rename_term] in HB;eapply transitive;[apply under;exact HB|apply extend_left].
Defined.
Definition from_point G h U b T M n t c i k r R0 N0 H0 S0 Q l L
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HP:derives G (ArithmeticConstructedForwardHistorySyntax.point M n t c i R0 N0 H0 S0 Q l L))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T (start M) k r i)) : derives G (ArithmeticHistoryStandardOutput.package U n t c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (start M))) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (start M))) G _ HP) as PHP;unfold raise in PHP;rewrite ArithmeticConstructedForwardHistorySyntax.point_rename in PHP;cbn [rename_term] in PHP.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 4 (ArithmeticFiniteSetActions.capacity (Succ (start M))) G _ HR) as PHR;unfold raise in PHR;rewrite ArithmeticFixedTowerReserve.reservoir_rename,start_rename in PHR;cbn [rename_term] in PHR.
 pose proof (ArithmeticCommonStandardChain.construct G (start M)) as EX;unfold ArithmeticCommonStandardChain.package,up in EX;rewrite start_rename in EX.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX];unfold raise;rewrite ArithmeticHistoryStandardOutput.package_rename.
 eapply (with_start _ (up 4 h) (up 4 U) (up 4 b) (up 4 T) (up 4 M) (up 4 n) (up 4 t) (up 4 c) (up 4 i) (up 4 k) (up 4 r) (up 4 R0) (up 4 N0) (up 4 H0) (up 4 S0) (up 4 Q) (up 4 l) (up 4 L) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply under;exact PHP|apply under;exact PHR|apply here].
Defined.
Definition construct G h U b T M n t c i k r
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HP:derives G (ArithmeticConstructedForwardHistorySyntax.package M n t c i))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T (start M) k r i)) : derives G (ArithmeticHistoryStandardOutput.package U n t c).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (ArithmeticConstructedForwardHistorySyntax.storage M) G _ HS) as PHS;unfold raise in PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS;cbn [rename_term] in PHS.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 7 (ArithmeticConstructedForwardHistorySyntax.storage M) G _ HR) as PHR;unfold raise in PHR;rewrite ArithmeticFixedTowerReserve.reservoir_rename,start_rename in PHR;cbn [rename_term] in PHR.
 unfold ArithmeticConstructedForwardHistorySyntax.package in HP;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP];unfold raise;rewrite ArithmeticHistoryStandardOutput.package_rename.
 eapply (from_point _ (up 7 h) (up 7 U) (up 7 b) (up 7 T) (up 7 M) (up 7 n) (up 7 t) (up 7 c) (up 7 i) (up 7 k) (up 7 r) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[apply under;exact PHS|apply here|apply under;exact PHR].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 11 (Imp (ArithmeticTowerSyntax.segment (Var 10) (Var 9) (Var 8) (Var 7)) (Imp (ArithmeticConstructedForwardHistorySyntax.package (Var 6) (Var 5) (Var 4) (Var 3) (Var 2)) (Imp (ArithmeticFixedTowerReserve.reservoir fixed_height (Var 10) (Var 9) (Var 8) (Var 7) (start (Var 6)) (Var 1) (Var 0) (Var 2)) (ArithmeticHistoryStandardOutput.package (Var 9) (Var 5) (Var 4) (Var 3))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 11 apply all_intro;do 3 apply imp_intro;eapply (construct _ (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));[do 2 apply under;apply here|apply under,here|apply here]. Defined.

End ArithmeticConstructedHistoryStandard.
