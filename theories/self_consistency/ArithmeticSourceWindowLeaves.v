From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
From PTSrk.SelfConsistency Require Import ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticReadbackFunctionality ArithmeticNormalReadIdentity ArithmeticNormalizedConstruction ArithmeticDigitSubstitution.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.
From PTSrk.SelfConsistency Require Import ArithmeticSourceEqualityPackets ArithmeticSourcePremiseInduction ArithmeticTypedSourceImagePrefix ArithmeticTypedModelSyntax ArithmeticTypedLiftModelActions ArithmeticTowerRowSyntax ArithmeticTowerSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTypedSourceTreeViews ArithmeticTypedSourceApplicationRules.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePacketWindow ArithmeticAdditionOrder.
From PTSrk.SelfConsistency Require Import ArithmeticWorkerBodyEnvironment ArithmeticWorkerBodyRows ArithmeticTermTowerBounds ArithmeticTowerFixedIteration ArithmeticTypedSourceTransfer ArithmeticTowerRowSyntax ArithmeticNumeralDeductions ArithmeticProductComparison.
From PTSrk.SelfConsistency Require Import ArithmeticSourceWindowBudget ArithmeticSourcePacketAccess ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImageContext ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceLeafBudget ArithmeticNaturalHeadRecovery ArithmeticNaturalFunctionality.
Module ArithmeticSourceWindowLeaves.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Import ArithmeticTypedSourcePackets.ArithmeticTypedSourcePackets ArithmeticTypedSourceImages.ArithmeticTypedSourceImages.
Import ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Import ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.

Local Ltac at_head F:=eapply ArithmeticTypedSourceLeafPackets.field;[exact F|solve [repeat first [apply ArithmeticTypedSourceLeafPackets.first|apply ArithmeticTypedSourceLeafPackets.later]]].
Definition numeric G e a c d v (M:derives G (model (e 0) (e 1) (Succ (e 0))))
 (Sg:derives G (ArithmeticSourcePacketWindow.stage e a)) (SL:derives G (Le (Add (a 0) c) (a 1)))
 (N:derives G (fact (e 1) (Succ (e 0)) Natural [d;v])):derives G (nat_value (ArithmeticSourcePacketWindow.output a) d v).
Proof.
 eapply ArithmeticNaturalHeadRecovery.recover;[exact M|apply original_model;exact (ArithmeticSourceWindowBudget.last_model _ _ _ Sg)|exact N|].
 eapply ArithmeticSourceLeafBudget.syntax_end;eapply transitive;[apply reflects;eapply and_left;exact N|].
 eapply transitive;[exact (ArithmeticSourceWindowBudget.checker_start _ _ _ Sg)|exact (ArithmeticSourceWindowBudget.pays 0 _ _ _ _ Sg (ArithmeticOrderDeductions.zero _ _) SL)].
Defined.
Definition sort_at G e a c z C g v (M:derives G (model (e 0) (e 1) (Succ (e 0))))
 (Sg:derives G (ArithmeticSourcePacketWindow.stage e a)) (SL:derives G (Le (Add (a 0) c) (a 1))) (K:derives G (Le (numeral 256) c))
 (PX:derives G (ArithmeticSourcePacketAccess.prefix e a z C)) (N:derives G (fact (e 1) (Succ (e 0)) Natural [g;v])):
 derives G (ArithmeticTypedSourceImages.packet (ArithmeticSourcePacketWindow.output a) (a 14) (a 15) (sort g) (sort (nc 0))).
Proof.
 pose proof (ArithmeticSourceLeafBudget.scope_size _ _ _ _ _ PX Sg) as D.
 assert (A:derives G (Le g (a 2))) by (eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|exact (ArithmeticSourceWindowBudget.checker_start _ _ _ Sg)]).
 pose proof (ArithmeticSourceLeafBudget.at_sort _ _ _ _ _ _ (and_left _ _ _ D) (and_right _ _ _ D) A (ArithmeticSourceWindowBudget.pays 256 _ _ _ _ Sg K SL)) as H.
 eapply ArithmeticTypedSourceImages.pack,ArithmeticTypedSourceImages.project,ArithmeticTypedSourceLeafPackets.sort_point.
 - exact (ArithmeticSourceWindowBudget.last_model _ _ _ Sg).
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ Wf);[exact (ArithmeticSourceWindowBudget.includes _ _ _ _ Sg SL)|eapply and_left;eapply and_right;exact PX].
 - eapply numeric;[exact M|exact Sg|exact SL|exact N].
 - repeat (apply and_intro;[eapply ArithmeticSourceLeafBudget.syntax_end;at_head H|]);apply eq_reflexivity.
 - repeat (apply and_intro;[eapply ArithmeticSourceLeafBudget.normal_end;at_head H|]);apply eq_reflexivity.
 - repeat (apply and_intro;[eapply ArithmeticSourceLeafBudget.normal_end;at_head H|]);apply eq_reflexivity.
 - repeat (apply and_intro;[eapply ArithmeticSourceLeafBudget.normal_end;at_head H|]);apply eq_reflexivity.
Defined.
Definition declaration G e a c z C d i A T s j g v (M:derives G (model (e 0) (e 1) (Succ (e 0))))
 (Sg:derives G (ArithmeticSourcePacketWindow.stage e a)) (SL:derives G (Le (Add (a 0) c) (a 1))) (K:derives G (Le (numeral 256) c))
 (PX:derives G (ArithmeticSourcePacketAccess.prefix e a z C)) (N:derives G (fact (e 1) (Succ (e 0)) Natural [d;i]))
 (GI:derives G (Le (Succ i) (a 14))) (E:derives G (ArithmeticTypedSourceImagePrefix.declaration (ArithmeticSourcePacketWindow.input a) (a 14) (a 15) i A T s j g v)):
 derives G (ArithmeticTypedSourceImages.packet (ArithmeticSourcePacketWindow.output a) (a 14) (a 15) (unary TVar d) A).
Proof.
 pose proof (ArithmeticSourceLeafBudget.scope_size _ _ _ _ _ PX Sg) as D;pose proof (and_left _ _ _ E) as LK.
 assert (DA:derives G (Le d (a 2))) by (eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 0 N)|exact (ArithmeticSourceWindowBudget.checker_start _ _ _ Sg)]).
 assert (DT:derives G (Le T (a 2))) by (eapply transitive;[apply reflects;exact (field_bound _ _ _ _ _ 2 LK)|exact (ArithmeticSourceWindowBudget.syntax_start _ _ _ Sg)]).
 pose proof (ArithmeticSourceLeafBudget.at_variable _ _ _ _ _ _ _ (and_left _ _ _ D) (and_right _ _ _ D) DA DT (ArithmeticSourceWindowBudget.pays 256 _ _ _ _ Sg K SL)) as H.
 pose proof (ArithmeticSourceWindowBudget.includes _ _ _ _ Sg SL) as INC.
 eapply ArithmeticTypedSourceImages.pack,ArithmeticTypedSourceImageBinders.variable_point.
 - exact (ArithmeticSourceWindowBudget.last_model _ _ _ Sg).
 - eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ Wf);[exact INC|eapply and_left;eapply and_right;exact PX].
 - eapply numeric;[exact M|exact Sg|exact SL|exact N].
 - exact GI.
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup);[exact INC|exact LK].
 - eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural);[exact INC|eapply and_left;eapply and_right;exact E].
 - eapply ArithmeticTypedSourceImages.image_up;[exact INC|eapply and_right;eapply and_right;exact E].
 - eapply ArithmeticSourceLeafBudget.syntax_end;at_head H.
 - eapply ArithmeticSourceLeafBudget.normal_end;at_head H.
 - repeat (apply and_intro;[eapply ArithmeticSourceLeafBudget.normal_end;at_head H|]);apply eq_reflexivity.
Defined.
Theorem variable_at G e a c z C d i A (M:derives G (model (e 0) (e 1) (Succ (e 0))))
 (Sg:derives G (ArithmeticSourcePacketWindow.stage e a)) (SL:derives G (Le (Add (a 0) c) (a 1))) (K:derives G (Le (numeral 256) c))
 (PX:derives G (ArithmeticSourcePacketAccess.prefix e a z C)) (N:derives G (fact (e 1) (Succ (e 0)) Natural [d;i]))
 (GI:derives G (Le (Succ i) (a 14))) (LK:derives G (fact (e 1) (Succ (e 0)) Lookup [C;i;A])):
 derives G (ArithmeticTypedSourceImages.packet (ArithmeticSourcePacketWindow.output a) (a 14) (a 15) (unary TVar d) A).
Proof.
 pose (f:=fun z=>5+z);pose (V:=bound (ArithmeticSourcePacketWindow.input a)).
 pose proof (push 5 V G _ M) as MM;unfold raise in MM;rewrite model_rename in MM.
 pose proof (push 5 V G _ Sg) as SH;unfold raise in SH;rewrite ArithmeticSourcePacketWindow.stage_rename in SH.
 pose proof (push 5 V G _ SL) as SS;pose proof (push 5 V G _ K) as SK.
 pose proof (push 5 V G _ PX) as SP;unfold raise in SP;rewrite ArithmeticSourcePacketAccess.prefix_rename in SP.
 pose proof (push 5 V G _ N) as NN;unfold raise in NN;rewrite fact_rename in NN.
 pose proof (push 5 V G _ GI) as SI.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (ArithmeticTypedSourceImagePrefix.select_at _ _ _ _ _ _ _ _ _ (and_right _ _ _ PX) LK)].
 unfold raise;rewrite ArithmeticTypedSourceImages.packet_rename,ArithmeticSourcePacketWindow.output_rename,ArithmeticArgumentPruning.unary_rename.
 eapply (declaration _ (acted f e) (acted f a) (up 5 c) (up 5 z) (up 5 C) (up 5 d) (up 5 i) (up 5 A) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
 - apply under;exact MM.
 - apply under;exact SH.
 - apply under;exact SS.
 - apply under;exact SK.
 - apply under;exact SP.
 - apply under;exact NN.
 - apply under;exact SI.
 - apply here.
Qed.
End ArithmeticSourceWindowLeaves.
Print Assumptions ArithmeticSourceWindowLeaves.sort_at.
Print Assumptions ArithmeticSourceWindowLeaves.variable_at.
