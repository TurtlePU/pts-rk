(** The exact structural charge for beta contraction and either annotated child step. These are EA deductions of the inequalities used by original-step standardization; no raw term code replaces the node count. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticStandardSubstitutionBudget ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticAdditionAssociativity.
Module ArithmeticStandardExtensionBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors .

Definition one_step z j:=Succ (Mul z j).
Lemma one_step_rename z j f : rename_term f (one_step z j)=one_step (rename_term f z) (rename_term f j).
Proof. reflexivity. Qed.
Lemma one_step_subst z j f : subst_term f (one_step z j)=one_step (subst_term f z) (subst_term f j).
Proof. reflexivity. Qed.
Definition beta_charge h hf i l z:=Add h (Add hf (Succ (ArithmeticStandardSubstitutionBudget.charge i z l))).
Definition original_count h hf a i l:=Add h (Add (Add hf (Add a i)) l).
Definition scaled_cons G z x y r (HZ:derives G (Le (Succ Zero) z)) (HY:derives G (Le y (Mul z r))) :
 derives G (Le (Add x y) (Mul z (Add x r))).
Proof. eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticAdditionOrder.monotone;[apply product_lower;exact HZ|exact HY]. Defined.
Definition scaled_tail G z x y (HZ:derives G (Le (Succ Zero) z)) :
 derives G (Le (Add (Mul z x) y) (Mul z (Add x y))).
Proof. eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticAdditionOrder.monotone;[apply reflexive|apply product_lower;exact HZ]. Defined.
Definition scaled_charge G z x y (HZ:derives G (Le (Succ Zero) z)) :
 derives G (Le (ArithmeticStandardSubstitutionBudget.charge x z y) (Mul z (Add x y))).
Proof. apply scaled_cons;[exact HZ|apply reflexive]. Defined.
Definition beta_successor G h hf i l z : derives G (Eq (beta_charge h hf i l z)
 (Succ (Add h (Add hf (ArithmeticStandardSubstitutionBudget.charge i z l))))).
Proof. eapply transitivity;[apply addition;[apply eq_reflexivity|apply arithmetic,addition_successor]|apply arithmetic,addition_successor]. Defined.
Definition beta_scaled G h hf i l z (HZ:derives G (Le (Succ Zero) z)) :
 derives G (Le (beta_charge h hf i l z) (one_step z (Add h (Add hf (Add i l))))).
Proof. eapply left_equality;[apply symmetry,beta_successor|].
 apply successor_monotone,scaled_cons;[exact HZ|apply scaled_cons;[exact HZ|apply scaled_charge;exact HZ]]. Defined.
Definition annotation_cover G h hf a i l :
 derives G (Le (Add h (Add hf (Add i l))) (original_count h hf a i l)).
Proof. apply ArithmeticAdditionOrder.right_monotone.
 eapply left_equality;[apply ArithmeticAdditionAssociativity.associative|].
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticAdditionOrder.right_monotone,ArithmeticDigitBounds.extend_left. Defined.
Definition beta G h hf a i l z (HZ:derives G (Le (Succ Zero) z)) :
 derives G (Le (beta_charge h hf i l z) (one_step z (original_count h hf a i l))).
Proof. eapply transitive;[apply beta_scaled;exact HZ|].
 apply successor_monotone,ArithmeticMultiplicationOrder.right_monotone,annotation_cover. Defined.
Definition one_step_monotone G z j w k (HZ:derives G (Le z w)) (HJ:derives G (Le j k)) :
 derives G (Le (one_step z j) (one_step w k)).
Proof. apply successor_monotone;eapply transitive;[apply ArithmeticStandardSubstitutionBudget.product_left;exact HZ|apply ArithmeticMultiplicationOrder.right_monotone;exact HJ]. Defined.
Definition left_successor G h x j : derives G (Eq (Add h (Add (Succ x) j)) (Succ (Add h (Add x j)))).
Proof. eapply transitivity;[apply addition;[apply eq_reflexivity|apply ArithmeticSuccessorDeductions.left_successor]|apply arithmetic,addition_successor]. Defined.
Definition right_successor G h i x : derives G (Eq (Add h (Add i (Succ x))) (Succ (Add h (Add i x)))).
Proof. eapply transitivity;[apply addition;[apply eq_reflexivity|apply arithmetic,addition_successor]|apply arithmetic,addition_successor]. Defined.
Definition node_left G h i j z p r
 (HP:derives G (Le (Succ Zero) p)) (HZ:derives G (Le z p)) (HR:derives G (Le r (one_step z i))) :
 derives G (Le (Add h (Add r j)) (one_step p (Add h (Add i j)))).
Proof.
 eapply transitive.
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.left_monotone.
   eapply transitive;[exact HR|apply one_step_monotone;[exact HZ|apply reflexive]].
 - eapply left_equality;[apply symmetry,left_successor|].
   apply successor_monotone,scaled_cons;[exact HP|apply scaled_tail;exact HP].
Defined.
Definition node_right G h i j z p r
 (HP:derives G (Le (Succ Zero) p)) (HZ:derives G (Le z p)) (HR:derives G (Le r (one_step z j))) :
 derives G (Le (Add h (Add i r)) (one_step p (Add h (Add i j)))).
Proof.
 eapply transitive.
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone.
   eapply transitive;[exact HR|apply one_step_monotone;[exact HZ|apply reflexive]].
 - eapply left_equality;[apply symmetry,right_successor|].
   apply successor_monotone,scaled_cons;[exact HP|apply scaled_cons;[exact HP|apply reflexive]].
Defined.
Definition parent_positive G z w : derives G (Le (Succ Zero) (Succ (Add z w))).
Proof. apply successor_monotone,ArithmeticOrderDeductions.zero. Defined.
Definition parent_left G z w : derives G (Le z (Succ (Add z w))).
Proof. apply successor_right,extend_right. Defined.
Definition parent_right G z w : derives G (Le w (Succ (Add z w))).
Proof. apply successor_right,ArithmeticDigitBounds.extend_left. Defined.

End ArithmeticStandardExtensionBudget.
