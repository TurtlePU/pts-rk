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
From PTSrk.SelfConsistency Require Import ArithmeticSourceRootReserve.
Module ArithmeticSourceBinderSchedule.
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

Definition scale_pair G k a b (K:derives G (Le k (Add a b))):derives G (Le (Mul k (Add a b)) (pair_term a b)).
Proof. unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticProductComparison.left_monotone;exact K. Defined.
Definition capacity G j r s c (E:derives G (Eq (pair_term j (pair_term r s)) c)) (R:derives G (Le (numeral 32) r)):
 derives G (Le (Add (Add s s) (numeral 4096)) c).
Proof.
 assert (A:derives G (Le (Mul (numeral 8) (Add r s)) (pair_term r s))).
 { apply scale_pair;eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 8);lia|];eapply transitive;[exact R|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (B:derives G (Le (Mul (numeral 16) (pair_term r s)) (pair_term j (pair_term r s)))).
 { eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticDigitBounds.extend_left|].
   apply scale_pair;eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eapply transitive;[apply (ArithmeticNumeralDeductions.order 32 16);lia|apply ArithmeticPairDeductions.tag_bound]. }
 eapply right_equality;[exact E|];eapply transitive;[|exact B];eapply transitive;[|apply ArithmeticMultiplicationOrder.right_monotone;exact A].
 eapply right_equality;[apply ArithmeticMultiplicationLaws.associative|].
 eapply right_equality;[apply multiplication_left,symmetry;apply ArithmeticNumeralDeductions.multiply|].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|];apply ArithmeticAdditionOrder.monotone.
 - eapply left_equality;[apply (ArithmeticNumeralDeductions.multiply 128 32)|apply ArithmeticMultiplicationOrder.right_monotone;exact R].
 - eapply left_equality;[apply symmetry,ArithmeticWorkerBodyCut.two_times|apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia].
Defined.
Definition domain_end i s:=Add i s.
Definition extend_from i s:=Fixed.advance 256 (domain_end i s).
Definition extend_to i s:=Fixed.advance 185 (extend_from i s).
Definition body_from i s:=Fixed.advance 256 (extend_to i s).
Definition body_end i s:=Add (body_from i s) s.
Definition finish i s:=Fixed.advance 2048 (body_end i s).
Definition swap G a b c:derives G (Eq (Add (Add a b) c) (Add (Add a c) b)).
Proof. eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition_right,ArithmeticAdditionOrder.commutative|apply symmetry,ArithmeticAdditionAssociativity.associative]. Defined.
Definition sum G i s k m:derives G (Eq (Add (Add (Add (Add i s) k) s) m) (Add i (Add (Add s s) (Add k m)))).
Proof.
 eapply transitivity;[apply addition_left,swap|].
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition_left,ArithmeticAdditionAssociativity.associative|apply ArithmeticAdditionAssociativity.associative].
Defined.
Definition total G i s:derives G (Eq (finish i s) (Add i (Add (Add s s) (numeral 2745)))).
Proof.
 unfold finish,body_end;eapply transitivity;[apply Fixed.advance_add|].
 change (body_from i s) with (Fixed.advance 697 (Add i s)).
 eapply transitivity;[apply addition_left,addition_left,Fixed.advance_add|].
 eapply transitivity;[apply sum|apply addition_right,addition_right,ArithmeticNumeralDeductions.add].
Defined.
Theorem fits G i s end_index c (P:derives G (Le (Add (Add s s) (numeral 4096)) c)) (W:derives G (Le (Add i c) end_index)):
 derives G (Le (finish i s) end_index).
Proof.
 eapply left_equality;[apply symmetry,total|];eapply transitive;[|exact W];apply ArithmeticAdditionOrder.right_monotone.
 eapply transitive;[|exact P];apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;lia.
Qed.
End ArithmeticSourceBinderSchedule.
Print Assumptions ArithmeticSourceBinderSchedule.capacity.
Print Assumptions ArithmeticSourceBinderSchedule.fits.
