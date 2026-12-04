(** The exact structural substitution charge j + nodes(target) * replacement_count, as EA deductions. Leaf and binary charges follow from proved semiring laws; no raw numeric code substitutes for the structural count. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticAdditionAssociativity.
Module ArithmeticStandardSubstitutionBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition charge j s l:=Add j (Mul s l).
Lemma charge_rename j s l f : rename_term f (charge j s l)=charge (rename_term f j) (rename_term f s) (rename_term f l).
Proof. reflexivity. Qed.
Lemma charge_subst j s l f : subst_term f (charge j s l)=charge (subst_term f j) (subst_term f s) (subst_term f l).
Proof. reflexivity. Qed.
Definition product_left G s t u (H:derives G (Le s t)) : derives G (Le (Mul s u) (Mul t u)).
Proof.
 eapply left_equality;[exact (ArithmeticMultiplicationLaws.commutative G u s)|].
 eapply right_equality;[exact (ArithmeticMultiplicationLaws.commutative G u t)|apply ArithmeticMultiplicationOrder.right_monotone;exact H].
Defined.
Definition monotone G j s l k t m (HJ:derives G (Le j k)) (HS:derives G (Le s t)) (HL:derives G (Le l m)) : derives G (Le (charge j s l) (charge k t m)).
Proof. apply ArithmeticAdditionOrder.monotone;[exact HJ|eapply transitive;[apply product_left;exact HS|apply ArithmeticMultiplicationOrder.right_monotone;exact HL]]. Defined.
Definition leaf G j l : derives G (Le j (charge j (Succ Zero) l)).
Proof. apply extend_right. Defined.
Definition selected G j l : derives G (Eq (Add j l) (charge j (Succ Zero) l)).
Proof. apply addition;[apply eq_reflexivity|apply symmetry;eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]]. Defined.
Definition regroup G i a j b : derives G (Eq (Add (Add i a) (Add j b)) (Add (Add i j) (Add a b))).
Proof.
 eapply transitivity;[apply ArithmeticAdditionAssociativity.associative|].
 eapply transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticPairEnvelope.swap_front]|].
 apply symmetry,ArithmeticAdditionAssociativity.associative.
Defined.
Definition joined_charge G i a j b l : derives G (Eq (Add (charge i a l) (charge j b l)) (charge (Add i j) (Add a b) l)).
Proof. eapply transitivity;[apply regroup|apply addition;[apply eq_reflexivity|apply symmetry,ArithmeticMultiplicationLaws.distribute_left]]. Defined.
Definition node_exact G h i a j b l : derives G (Eq (Add h (Add (charge i a l) (charge j b l))) (charge (Add h (Add i j)) (Add a b) l)).
Proof. eapply transitivity;[apply addition;[apply eq_reflexivity|apply joined_charge]|apply symmetry,ArithmeticAdditionAssociativity.associative]. Defined.
Definition node G h i j a b l x y (HA:derives G (Le x (charge i a l))) (HB:derives G (Le y (charge j b l))) :
 derives G (Le (Add h (Add x y)) (charge (Add h (Add i j)) (Succ (Add a b)) l)).
Proof.
 eapply transitive.
 - eapply right_equality;[apply node_exact|apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.monotone;[exact HA|exact HB]].
 - apply monotone;[apply reflexive|apply successor_right,reflexive|apply reflexive].
Defined.

End ArithmeticStandardSubstitutionBudget.
