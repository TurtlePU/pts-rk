(** Initialize the history fold from literal original scope using constructed Standard identity. A reserve for the original length bound covers the actual shorter history; no identity or history choice is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticHistoryStandardBounds ArithmeticHistoryStandardSyntax ArithmeticHistoryFoldSyntax ArithmeticHistoryFold ArithmeticFixedTowerReserve ArithmeticStandardChainSyntax ArithmeticModelCarrier ArithmeticStandardIdentity ArithmeticStandardBounds ArithmeticStandardBoundedPrefix ArithmeticNormalHistorySyntax ArithmeticNormalStepProgram ArithmeticTowerSyntax ArithmeticMultiplicationOrder.
Module ArithmeticHistoryStandardStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHistoryStandardBounds.ArithmeticHistoryStandardBounds.
Definition start M:=Add M (ArithmeticStandardBounds.limit M).
Lemma start_rename M f : rename_term f (start M)=start (rename_term f M).
Proof. unfold start;cbn [rename_term];rewrite ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Lemma start_subst M f : subst_term f (start M)=start (subst_term f M).
Proof. unfold start;cbn [subst_term];rewrite ArithmeticStandardBounds.limit_subst;reflexivity. Qed.
Definition start_cover G M : derives G (Le M (start M)).
Proof. apply extend_right. Defined.
Definition start_identity G M : derives G (Le (ArithmeticStandardBounds.limit M) (start M)).
Proof. apply extend_left. Defined.
Definition initialize G M R0 N0 H0 S0 R N H S n t
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (HN:derives G (ArithmeticStandardChainSyntax.common (start M) R N H S))
 (HT:derives G (fact R0 (Succ M) Scope [n;t])) :
 derives G (ArithmeticHistoryStandardSyntax.state (start M) R N H S n t Zero t).
Proof.
 unfold ArithmeticHistoryStandardSyntax.state;apply and_intro;[exact HN|apply and_intro].
 - exact (ArithmeticModelCarrier.original_fact G M (start M) R0 R Scope [n;t] (start_cover G M) (ArithmeticStandardChainSyntax.original G M M M M R0 N0 H0 S0 HM) (ArithmeticStandardChainSyntax.original G (start M) (start M) (start M) (start M) R N H S HN) HT).
 - exact (ArithmeticStandardIdentity.identity G M R0 (start M) N (Succ (start M)) H (start M) S n t (ArithmeticStandardChainSyntax.original G M M M M R0 N0 H0 S0 HM) (ArithmeticStandardChainSyntax.head G (start M) (start M) (start M) (start M) R N H S HN) (ArithmeticStandardChainSyntax.standard G (start M) (start M) (start M) (start M) R N H S HN) (start_identity G M) (start_identity G M) HT).
Defined.
Definition restrict G h U b T B k r i l (HL:derives G (Le l i))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T B k r i)) :
 derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T B k r l).
Proof. apply and_intro;[eapply and_left;exact HR|apply and_intro;[eapply and_left;eapply and_right;exact HR|]].
 eapply transitive;[unfold ArithmeticFixedTowerReserve.room;apply ArithmeticAdditionOrder.right_monotone,ArithmeticMultiplicationOrder.right_monotone;exact HL|eapply and_right;eapply and_right;exact HR].
Defined.
Definition run G h U b T M R0 N0 H0 S0 Q n t c i l L k r R N H S Rf Nf Hf Sf
 (HS:derives G (ArithmeticTowerSyntax.segment h U b T))
 (HM:derives G (ArithmeticStandardChainSyntax.common M R0 N0 H0 S0))
 (MQ:derives G (ArithmeticNormalStepProgram.model M N0 (Succ M) Q))
 (HT:derives G (fact R0 (Succ M) Scope [n;t]))
 (HH:derives G (ArithmeticNormalHistorySyntax.point M Q n t c i l L))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir fixed_height h U b T (start M) k r i))
 (HN:derives G (ArithmeticStandardChainSyntax.common (start M) R N H S))
 (HF:derives G (ArithmeticStandardChainSyntax.common U Rf Nf Hf Sf)) :
 derives G (ArithmeticStandardBoundedPrefix.result U Sf n t c U).
Proof.
 pose proof (and_right _ _ _ HH) as HP.
 eapply (ArithmeticHistoryFold.run G h U b T M R0 N0 H0 S0 Q L n t c Rf Nf Hf Sf l (start M) R N H S Zero t k r);[exact HS|exact HM|exact MQ|exact HF|exact (ArithmeticNormalHistorySyntax.initial G M Q n t c l L HP)|].
 unfold ArithmeticHistoryFoldSyntax.input;apply and_intro;[exact (initialize G M R0 N0 H0 S0 R N H S n t HM HN HT)|apply and_intro;[apply start_cover|apply and_intro;[exact (ArithmeticNormalHistorySyntax.last G M Q n t c l L HP)|apply and_intro;[exact (ArithmeticNormalHistorySyntax.trace_rows G M Q n t c l L HP)|]]]].
 exact (restrict G h U b T (start M) k r i l (and_left _ _ _ HH) HR).
Defined.

End ArithmeticHistoryStandardStart.
