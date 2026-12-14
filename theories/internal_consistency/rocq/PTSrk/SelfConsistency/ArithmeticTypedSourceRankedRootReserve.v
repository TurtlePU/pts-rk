(** A source window multiplied by the square of the overall source tree code
    still fits in the supplied cut height above the initial model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticSubstitutionComposition ArithmeticFormulaActions ArithmeticFormulaSubstitution ArithmeticDigitSubstitution ArithmeticDomainSyntax
 ArithmeticDoubleTowerDomain ArithmeticTowerSyntax ArithmeticTowerDeductions ArithmeticHalvingDeductions
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCutCubicHeight ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews ArithmeticBottomBinarySize ArithmeticBinaryLength ArithmeticCheckerFacts
 ArithmeticClauseRenaming ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerRules ArithmeticCheckerProgram ArithmeticFactTransport
 ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticClauseAssignments ArithmeticWitnessAssignments
 ArithmeticFiniteSetActions ArithmeticHornModelSubstitution ArithmeticCheckerArithmetization ArithmeticInductionSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedClauseSyntax ArithmeticBoundedBlockSubstitution ArithmeticTraceInputBounds ArithmeticCutTreeBudget ArithmeticTowerDigitGrowth ArithmeticWorkerBodyRows ArithmeticTowerRowSyntax ArithmeticQuarterGrowth ArithmeticHalvingOrder ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticPairDeductions ArithmeticCallBounds ArithmeticDigitBounds ArithmeticExponentLaws.
From PTSrk.SelfConsistency Require Import ArithmeticTraceCutWorkspace ArithmeticWorkerBodyCut ArithmeticNumeralDeductions ArithmeticMultiplicationLaws ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticDiscreteOrder.
From PTSrk.SelfConsistency Require Import ArithmeticTreeCodeWorkspace ArithmeticSourceWindowBudget ArithmeticTowerFixedIteration ArithmeticAdditionAssociativity StructuralCodes ArithmeticSourcePacketWindow ArithmeticNumericConstructors ArithmeticStructuralCallBounds ArithmeticNormalizedProgram.
From PTSrk.SelfConsistency Require Import ArithmeticSourceRootReserve ArithmeticTypedSourceApplicationReserve.
Module ArithmeticTypedSourceRankedRootReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticFormulaSubstitution.ArithmeticFormulaSubstitution ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticTowerSyntax.ArithmeticTowerSyntax
 ArithmeticHalvingDeductions.ArithmeticHalvingDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeDeductions.ArithmeticTreeDeductions
 ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews ArithmeticCutCubicHeight.ArithmeticCutCubicHeight
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax.

Import ArithmeticWorkerBodyRows.ArithmeticWorkerBodyRows ArithmeticTowerRowSyntax.ArithmeticTowerRowSyntax ArithmeticCutTreeBudget.ArithmeticCutTreeBudget.


Import StructuralCodes.
Definition sq x:=Mul x x.
Definition weight K c:=Mul c (sq K).
Definition full c:=weight c c.
Definition left_square G x y : derives G (Le (sq x) (pair_term x y)).
Proof. eapply transitive;[apply ArithmeticProductComparison.monotone;apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticTypedSourceApplicationReserve.square]. Defined.
Definition quartic G V R c j (F:derives G (fact R (Succ V) Tree [c;j])):derives G (Le (sq (sq c)) V).
Proof. eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact F].
 unfold invoke;cbn [tuple_term opcode_number];eapply transitive;[|apply ArithmeticTypedSourceApplicationReserve.right_square].
 apply ArithmeticProductComparison.monotone;apply left_square.
Defined.
Definition eight G V R c j (M:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) Tree [c;j])):
 derives G (Le (ArithmeticQuarterGrowth.four (ArithmeticQuarterGrowth.twice (full c))) V).
Proof.
 pose proof (ArithmeticSourceRootReserve.large _ _ _ _ _ M F) as C.
 eapply transitive;[|exact (quartic _ _ _ _ _ F)].
 eapply left_equality;[apply symmetry;eapply transitivity;[apply ArithmeticSourceRootReserve.four_times|];
  eapply transitivity;[apply multiplication_right,ArithmeticWorkerBodyCut.two_times|];
  eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.associative|apply multiplication_left,ArithmeticNumeralDeductions.multiply]|].
 unfold full,weight,sq;eapply left_equality;[apply ArithmeticMultiplicationLaws.associative|].
 apply ArithmeticProductComparison.monotone;[apply ArithmeticProductComparison.monotone;[eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 8);lia|exact C]|apply reflexive]|apply reflexive].
Defined.
Theorem paid G V R c j h q (M:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) Tree [c;j]))
 (H:derives G (half V h)) (QH:derives G (half h q)):
 derives G (And (Le (Add (ArithmeticTowerFixedIteration.advance 256 q) (full c)) h) (Le V (Exp q))).
Proof.
 assert (BC:derives G (Le (numeral 256) (full c))) by
  (eapply transitive;[exact (ArithmeticSourceRootReserve.large _ _ _ _ _ M F)|apply ArithmeticTypedSourceApplicationReserve.grows]).
 assert (X:derives G (Le (ArithmeticQuarterGrowth.twice (ArithmeticQuarterGrowth.twice (full c))) h)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact (eight _ _ _ _ _ M F)|apply ArithmeticHalvingOrder.upper;exact H]).
 assert (Y:derives G (Le (Add (full c) (full c)) q)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact X|apply ArithmeticHalvingOrder.upper;exact QH]).
 apply and_intro.
 - eapply left_equality;[apply symmetry,addition_left,ArithmeticTowerFixedIteration.advance_add|].
   eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply transitive;[|apply ArithmeticHalvingOrder.lower;exact QH].
   apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact BC|exact Y].
 - eapply and_right;exact (ArithmeticSourceRootReserve.paid _ _ _ _ _ _ _ M F H QH).
Defined.
End ArithmeticTypedSourceRankedRootReserve.
Print Assumptions ArithmeticTypedSourceRankedRootReserve.quartic.
Print Assumptions ArithmeticTypedSourceRankedRootReserve.paid.
