(** Forward readback from an actual ReadN and a counted Standard path.
    Both supplied tower segments and their numeric reserves stay explicit;
    the new readback and its helper models are constructed inside EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticNormalCarrier ArithmeticReadbackNormalTransport
 ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardChainSyntax ArithmeticStandardChainTransport
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardModelSyntax ArithmeticReadbackStandardModels
 ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax ArithmeticReadbackCostProgram.
From PTSrk.SelfConsistency Require Import ArithmeticReadbackCommonChain
 ArithmeticAdditionOrder ArithmeticProductComparison ArithmeticFixedTowerReserve
 ArithmeticForwardReservoir ArithmeticForwardTransitionBounds ArithmeticTowerSyntax ArithmeticTowerRowSyntax
 ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart ArithmeticForwardState ArithmeticForwardIterationSyntax
 ArithmeticConstructedForwardReadback ArithmeticConstructedStandardReadbackSyntax.
Module ArithmeticReadbackForwardAdapter.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Definition lower_count G depth h M b T B k r c i
 (BI:derives G (Le i c))
 (HR:derives G (ArithmeticFixedTowerReserve.reservoir depth h M b T B k r c)) :
 derives G (ArithmeticFixedTowerReserve.reservoir depth h M b T B k r i).
Proof.
 apply and_intro;[eapply and_left;exact HR|].
 apply and_intro;[eapply and_left;eapply and_right;exact HR|].
 eapply transitive;[|eapply and_right;eapply and_right;exact HR].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|].
 apply ArithmeticProductComparison.monotone;[apply reflexive|exact BI].
Defined.
Definition after_count G W R N H S n t c v j u h M b T k r g U d V p w i
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (HR:derives G (ArithmeticReadbackCommonChain.result W R N S n t c v))
 (SU:derives G (fact R (Succ W) Scope [n;u]))
 (SP:derives G (ArithmeticStandardProgram.fact W S n t j u))
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HT:derives G (ArithmeticTowerSyntax.segment g U d V))
 (HF:derives G (ArithmeticForwardReservoir.reservoir h M b T W k r c))
 (HH:derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c))
 (BI:derives G (Le i c))
 (SI:derives G (ArithmeticStandardProgram.fact W S n t i v)) :
 derives G (ArithmeticConstructedStandardReadbackSyntax.package U n u v).
Proof.
 eapply (ArithmeticConstructedForwardReadback.construct G h M b T n v i W R N H S t j u k r g U d V p w).
 - exact HS.
 - apply and_intro.
   + apply and_intro;[exact HM|apply and_intro;[exact SU|apply and_intro;[exact SI|apply and_intro;[exact SP|]]]].
     eapply and_left;eapply and_right;eapply and_right;exact HR.
   + exact (lower_count G ArithmeticForwardTransitionBounds.fixed_height h M b T W k r c i BI HF).
 - exact HT.
 - exact (lower_count G ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c i BI HH).
Defined.
Definition from_result G W R N H S n t c v j u h M b T k r g U d V p w
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (HR:derives G (ArithmeticReadbackCommonChain.result W R N S n t c v))
 (SU:derives G (fact R (Succ W) Scope [n;u]))
 (SP:derives G (ArithmeticStandardProgram.fact W S n t j u))
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HT:derives G (ArithmeticTowerSyntax.segment g U d V))
 (HF:derives G (ArithmeticForwardReservoir.reservoir h M b T W k r c))
 (HH:derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c))
 : derives G (ArithmeticConstructedStandardReadbackSyntax.package U n u v).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HR))) as CT.
 pose proof (renaming _ _ Datatypes.S HM) as PHM;rewrite ArithmeticStandardChainSyntax.common_rename in PHM.
 pose proof (renaming _ _ Datatypes.S HR) as PHR;rewrite ArithmeticReadbackCommonChain.result_rename in PHR.
 pose proof (renaming _ _ Datatypes.S SU) as PSU;rewrite fact_rename in PSU.
 pose proof (renaming _ _ Datatypes.S SP) as PSP;rewrite ArithmeticStandardProgram.fact_rename in PSP.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite ArithmeticTowerRowSyntax.segment_rename in PHS.
 pose proof (renaming _ _ Datatypes.S HT) as PHT;rewrite ArithmeticTowerRowSyntax.segment_rename in PHT.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite ArithmeticForwardReservoir.reservoir_rename in PHF.
 pose proof (renaming _ _ Datatypes.S HH) as PHH;rewrite ArithmeticFixedTowerReserve.reservoir_rename,ArithmeticHistoryStandardStart.start_rename in PHH.
 unfold ArithmeticReadbackCommonChain.counted in CT.
 eapply ex_elim;[exact CT|].
 unfold shift_formula;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename.
 eapply after_count;[relax PHM|relax PHR|relax PSU|relax PSP|relax PHS|relax PHT|relax PHF|relax PHH|eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition construct G B0 V0 R0 T0 W R N H S n t c v j u h M b T k r g U d V p w
 (HI:derives G (ArithmeticReadbackCommonChain.input B0 V0 R0 T0 n t c v))
 (HC:derives G (ArithmeticReadbackCommonChain.capacities B0 V0 W))
 (HM:derives G (ArithmeticStandardChainSyntax.common W R N H S))
 (SU:derives G (fact R (Succ W) Scope [n;u]))
 (SP:derives G (ArithmeticStandardProgram.fact W S n t j u))
 (HS:derives G (ArithmeticTowerSyntax.segment h M b T))
 (HT:derives G (ArithmeticTowerSyntax.segment g U d V))
 (HF:derives G (ArithmeticForwardReservoir.reservoir h M b T W k r c))
 (HH:derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height g U d V (ArithmeticHistoryStandardStart.start M) p w c))
 : derives G (ArithmeticConstructedStandardReadbackSyntax.package U n u v).
Proof. exact (from_result G W R N H S n t c v j u h M b T k r g U d V p w HM
 (ArithmeticReadbackCommonChain.export G B0 V0 R0 T0 W R N H S n t c v HI HM HC)
 SU SP HS HT HF HH). Defined.
End ArithmeticReadbackForwardAdapter.
Print Assumptions ArithmeticReadbackForwardAdapter.construct.
