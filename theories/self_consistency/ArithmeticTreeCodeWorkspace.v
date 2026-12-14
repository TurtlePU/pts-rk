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
From PTSrk.SelfConsistency Require Import ArithmeticTraceCutWorkspace ArithmeticWorkerBodyCut ArithmeticNumeralDeductions ArithmeticProductComparison ArithmeticMultiplicationOrder ArithmeticDiscreteOrder.
Module ArithmeticTreeCodeWorkspace.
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

Definition double_left G x y : derives G (Le (Add x x) (pair_term x y)).
Proof.
 unfold pair_term;apply ArithmeticAdditionOrder.left_monotone;eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticPairDeductions.square_lower].
Defined.
Definition double_right G tag y (K:derives G (Le (numeral 2) tag)):derives G (Le (Add y y) (pair_term tag y)).
Proof.
 unfold pair_term;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 eapply left_equality;[apply symmetry,ArithmeticWorkerBodyCut.two_times|].
 apply ArithmeticProductComparison.monotone;[eapply transitive;[exact K|apply ArithmeticAdditionCancellation.extend_right]|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition tree_space G V R c j (F:derives G (fact R (Succ V) Tree [c;j])) : derives G (Le (ArithmeticQuarterGrowth.four c) V).
Proof.
 eapply transitive;[|apply ArithmeticDiscreteOrder.reflects;eapply and_left;exact F].
 unfold ArithmeticQuarterGrowth.four,ArithmeticQuarterGrowth.twice,invoke;cbn [tuple_term opcode_number].
 eapply transitive;[|apply double_right,ArithmeticNumeralDeductions.order;lia].
 apply ArithmeticAdditionOrder.monotone;apply double_left.
Defined.
Definition positions G V R c j h q (F:derives G (fact R (Succ V) Tree [c;j])) (H:derives G (half V h)) (Q:derives G (half h q))
 (L:derives G (Le (numeral 64) V)):derives G (And (Le (Add q c) h) (Le V (Exp q))).
Proof.
 assert (HC:derives G (Le (Add c c) h)) by (apply ArithmeticHalvingOrder.double_cancel;eapply transitive;[apply (tree_space G V R c j F)|apply ArithmeticHalvingOrder.upper;exact H]).
 apply and_intro.
 - eapply transitive;[|apply ArithmeticHalvingOrder.lower;exact Q];apply ArithmeticAdditionOrder.right_monotone,ArithmeticHalvingOrder.double_cancel.
   eapply transitive;[exact HC|apply ArithmeticHalvingOrder.upper;exact Q].
 - apply ArithmeticCallBounds.forget_successor;eapply and_right;eapply and_right;exact (ArithmeticQuarterGrowth.quarters G V h q H Q L).
Defined.
Definition credit V c h M b T:=BEx h (And (Le (Add (Var 0) (shift_term c)) (shift_term h))
  (above (shift_term T) (shift_term b) (shift_term M) (Var 0) (shift_term V))).
Lemma credit_rename V c h M b T f : rename_formula f (credit V c h M b T)=credit (rename_term f V) (rename_term f c) (rename_term f h) (rename_term f M) (rename_term f b) (rename_term f T).
Proof. unfold credit,BEx;cbn [rename_formula rename_term];rewrite above_rename,!rename_shift;reflexivity. Qed.
Definition entry G V c h M b T q (Sg:derives G (segment h M b T)) (Q:derives G (And (Le (Add q c) h) (Le V (Exp q)))):derives G (credit V c h M b T).
Proof.
 assert (L:derives G (Le q h)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply and_left;exact Q]).
 pose proof (ArithmeticTowerDigitGrowth.lower _ _ _ _ _ _ Sg L) as D.
 pose proof (renaming _ _ S L) as SL;pose proof (renaming _ _ S (and_left _ _ _ Q)) as SR;pose proof (renaming _ _ S (and_right _ _ _ Q)) as SW.
 eapply ex_elim;[exact D|];unfold shift_formula;rewrite credit_rename;unfold credit;apply (ex_intro _ _ (shift_term q)).
 unfold inst;cbn [subst_formula subst_term];rewrite above_subst,!instantiate_shift_term.
 apply and_intro;[apply under;exact SL|apply and_intro;[apply under;exact SR|]].
 eapply (witness _ _ _ _ _ _ (Var 0));[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|].
 eapply transitive;[apply under;exact SW|eapply and_right;eapply and_right;apply here].
Defined.
Theorem from_segment G V R c j h M b T (F:derives G (fact R (Succ V) Tree [c;j])) (H:derives G (half V h))
 (Sg:derives G (segment h M b T)) (L:derives G (Le (numeral 64) V)):derives G (credit V c h M b T).
Proof.
 pose proof (renaming _ _ S F) as X;rewrite fact_rename in X.
 pose proof (renaming _ _ S Sg) as SG;rewrite segment_rename in SG.
 pose proof (renaming _ _ S H) as SH;pose proof (renaming _ _ S L) as B.
 eapply ex_elim;[exact (all_elim G _ h (closed G _ ArithmeticHalvingDeductions.total_all))|];unfold shift_formula;rewrite credit_rename.
 eapply (entry _ _ _ _ _ _ _ (Var 0));[apply under;exact SG|].
 eapply positions;[apply under;exact X|apply under;exact SH|eapply and_right;apply here|apply under;exact B].
Defined.
End ArithmeticTreeCodeWorkspace.
Print Assumptions ArithmeticTreeCodeWorkspace.tree_space.
Print Assumptions ArithmeticTreeCodeWorkspace.from_segment.
