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
Module ArithmeticSourceRootReserve.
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
Module Root:=ArithmeticTypedSourceTreeViews.ArithmeticTypedSourceTreeViews.
Module Fixed:=ArithmeticTowerFixedIteration.ArithmeticTowerFixedIteration.
Module Q:=ArithmeticQuarterGrowth.ArithmeticQuarterGrowth.
Definition four_times G x:derives G (Eq (Q.four x) (Mul (numeral 4) x)).
Proof.
 unfold Q.four,Q.twice;eapply transitivity;[apply addition;apply ArithmeticWorkerBodyCut.two_times|].
 eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|apply multiplication_left,ArithmeticNumeralDeductions.add].
Defined.
Definition outer G x:derives G (Le (Q.four x) (pair_term (numeral 10) x)).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[apply symmetry,four_times|];apply ArithmeticProductComparison.monotone;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply (ArithmeticNumeralDeductions.order 10 4);lia|apply ArithmeticAdditionCancellation.extend_right].
Defined.
Definition eight G V R c j (F:derives G (fact R (Succ V) Tree [c;j])):derives G (Le (Q.four (Q.twice c)) V).
Proof.
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact F].
 unfold invoke;cbn [tuple_term opcode_number];eapply transitive;[|apply outer].
 unfold Q.four,Q.twice;apply ArithmeticAdditionOrder.monotone;apply ArithmeticAdditionOrder.monotone;apply ArithmeticTreeCodeWorkspace.double_left.
Defined.
Definition large G V R c j (M:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) Tree [c;j])):derives G (Le (numeral 256) c).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact (Root.unpack_node G V R c j M F)].
 unfold raise;cbn [rename_formula];rewrite ArithmeticCallSyntax.numeral_rename;eapply ArithmeticSourceWindowBudget.cost;eapply and_left;apply here.
Defined.
Definition paid G V R c j h q (M:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) Tree [c;j]))
 (H:derives G (half V h)) (QH:derives G (half h q)):
 derives G (And (Le (Add (Fixed.advance 256 q) c) h) (Le V (Exp q))).
Proof.
 pose proof (large _ _ _ _ _ M F) as C.
 assert (HC:derives G (Le (Q.twice (Q.twice c)) h)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[apply (eight G V R c j F)|apply ArithmeticHalvingOrder.upper;exact H]).
 assert (QC:derives G (Le (Add c c) q)) by
  (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[exact HC|apply ArithmeticHalvingOrder.upper;exact QH]).
 apply and_intro.
 - eapply left_equality;[apply symmetry,addition_left,Fixed.advance_add|].
   eapply left_equality;[apply symmetry,ArithmeticAdditionAssociativity.associative|].
   eapply transitive;[|apply ArithmeticHalvingOrder.lower;exact QH].
   apply ArithmeticAdditionOrder.right_monotone;eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact C|exact QC].
 - apply ArithmeticCallBounds.forget_successor;eapply and_right;eapply and_right;eapply ArithmeticQuarterGrowth.quarters;[exact H|exact QH|].
   eapply transitive;[apply (ArithmeticNumeralDeductions.order 256 64);lia|].
   eapply transitive;[exact C|apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 0 F)].
Defined.
Definition empty_head G V R c j t (F:derives G (fact R (Succ V) Tree [c;tj (nc 0) (atom GEmpty) t j])):
 derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Wf [Zero;atom GEmpty]) V).
Proof.
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact F].
 unfold ArithmeticNormalizedProgram.query,invoke;cbn [ArithmeticNormalizedProgram.slot opcode_number tuple_term].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;lia|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[|apply ArithmeticOrderDeductions.reflexive];unfold tj,unary,atom.
 eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 26);lia|apply ArithmeticPairDeductions.tag_bound].
Defined.
Definition zero G V R c j (M:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) Tree [c;j])):
 derives G (fact R (Succ V) Natural [nc 0;Zero]).
Proof.
 eapply ArithmeticNumericConstructors.zero;[exact M|].
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact F].
 unfold invoke;cbn [opcode_number tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;lia|].
 do 2 (apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticOrderDeductions.zero|]);apply ArithmeticOrderDeductions.reflexive.
Defined.
End ArithmeticSourceRootReserve.
Print Assumptions ArithmeticSourceRootReserve.paid.
Print Assumptions ArithmeticSourceRootReserve.empty_head.
