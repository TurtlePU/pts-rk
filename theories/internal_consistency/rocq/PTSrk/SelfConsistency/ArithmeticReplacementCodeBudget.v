(** Affine exponent composition for simultaneous replacement. One structural
    node pays for an environment lift, an affine successor and both pairing
    layers. No bound on the computed replacement is a premise. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticExponentialSlack
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds
 ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticRawExponentBudget ArithmeticCheckerProgram ArithmeticBinaryConstructors.
Module ArithmeticReplacementCodeBudget.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.

Definition gain a e:=Mul (Succ e) (Exp a).
Definition rate h:=Add h (numeral 8).
Definition budget h e s:=gain (Mul (rate h) s) e.
Definition common h s:=Succ (Add (Mul (rate h) s) h).
Definition lift_cost B K L:=ArithmeticNumericEnvelopes.ambient (Add K (Add B (Succ L))).
Lemma gain_rename a e f : rename_term f (gain a e)=gain (rename_term f a) (rename_term f e).
Proof. reflexivity. Qed.
Lemma gain_subst a e f : subst_term f (gain a e)=gain (subst_term f a) (subst_term f e).
Proof. reflexivity. Qed.
Lemma budget_rename h e s f : rename_term f (budget h e s)=budget (rename_term f h) (rename_term f e) (rename_term f s).
Proof. reflexivity. Qed.
Lemma budget_subst h e s f : subst_term f (budget h e s)=budget (subst_term f h) (subst_term f e) (subst_term f s).
Proof. reflexivity. Qed.
Lemma lift_cost_rename B K L f : rename_term f (lift_cost B K L)=lift_cost (rename_term f B) (rename_term f K) (rename_term f L).
Proof. reflexivity. Qed.
Definition monotone G a b e (HA:derives G (Le a b)) : derives G (Le (gain a e) (gain b e)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentLaws.monotone;exact HA. Defined.
Definition input_monotone G a e f (HE:derives G (Le e f)) : derives G (Le (gain a e) (gain a f)).
Proof. apply ArithmeticProductComparison.left_monotone,successor_monotone;exact HE. Defined.
Definition input_lower G a e : derives G (Le e (gain a e)).
Proof. eapply transitive;[apply successor_right,reflexive|apply ArithmeticRawExponentBudget.factor_right,ArithmeticDigitBounds.positive]. Defined.
Definition exponent_lower G a e : derives G (Le a (gain a e)).
Proof.
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower|].
 apply ArithmeticDigitBounds.product_lower,ArithmeticRawExponentBudget.successor_positive.
Defined.
Definition compose G a b e : derives G (Le (gain b (gain a e)) (gain (Succ (Add a b)) e)).
Proof.
 eapply transitive with (t:=Mul (Mul (Succ e) (Exp (Succ a))) (Exp b)).
 - apply ArithmeticProductComparison.left_monotone.
   eapply transitive;[apply ArithmeticRawExponentBudget.successor_scaled,ArithmeticRawExponentBudget.successor_positive|].
   apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentialSlack.exponential_step.
 - eapply right_equality;[|apply reflexive].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.associative|].
   apply multiplication_right;eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
   apply exponential,ArithmeticSuccessorDeductions.left_successor.
Defined.
Definition binary_gain G a e : derives G (Le (level 2 (gain a e)) (gain (Succ (Succ (Succ (Succ a)))) e)).
Proof.
 eapply transitive;[apply ArithmeticRawExponentBudget.level_scaled,ArithmeticRawExponentBudget.successor_positive|].
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentialSlack.binary_exponential.
Defined.
Definition common_lower G h s : derives G (Le h (common h s)).
Proof. apply successor_right,ArithmeticDigitBounds.extend_left. Defined.
Definition first_child G h e i j : derives G (Le (budget h e i) (gain (common h (Add i j)) e)).
Proof.
 apply monotone;eapply transitive;[apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticAdditionCancellation.extend_right|].
 apply successor_right,ArithmeticAdditionCancellation.extend_right.
Defined.
Definition second_child G h e f i j (HF:derives G (Le f (gain h e))) :
 derives G (Le (budget h f j) (gain (common h (Add i j)) e)).
Proof.
 eapply transitive;[apply input_monotone;exact HF|].
 eapply transitive;[apply compose|].
 apply monotone,successor_monotone.
 eapply left_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionOrder.left_monotone,ArithmeticMultiplicationOrder.right_monotone,ArithmeticDigitBounds.extend_left.
Defined.
Definition parent_cost G h s : derives G
 (Le (Succ (Succ (Succ (Succ (common h s))))) (Mul (rate h) (Succ s))).
Proof.
 unfold common.
 eapply left_equality.
 - do 5 (eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor]);apply eq_reflexivity.
 - eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
   apply ArithmeticAdditionOrder.right_monotone;unfold rate.
   eapply left_equality.
   + do 5 (eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|apply successor]);apply arithmetic,addition_zero.
   + apply ArithmeticAdditionOrder.right_monotone.
     change (derives G (Le (numeral 5) (numeral 8))).
     apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition node G q h e f i j a b
 (HH:derives G (Le (numeral 6) h)) (HF:derives G (Le f (gain h e)))
 (HA:derives G (envelope (budget h e i) a)) (HB:derives G (envelope (budget h f j) b)) :
 derives G (envelope (budget h e (Succ (Add i j))) (binary (ArithmeticBinaryConstructors.tag q) a b)).
Proof.
 eapply (enlarge _ (level 2 (gain (common h (Add i j)) e))).
 - eapply transitive;[apply binary_gain|apply monotone,parent_cost].
 - apply pair_envelope.
   + apply small_literal;[destruct q;cbn [ArithmeticBinaryConstructors.tag tag_number];lia|].
     eapply transitive;[|apply next_increases].
     eapply transitive;[|apply exponent_lower].
     eapply transitive;[|apply common_lower].
     eapply transitive;[|exact HH];apply ArithmeticNumeralDeductions.order;lia.
   + apply pair_envelope.
     * eapply enlarge;[apply first_child|exact HA].
     * eapply enlarge;[apply second_child;exact HF|exact HB].
Defined.
Definition lift_exponent G B K e l L (HL:derives G (Le l L)) :
 derives G (Le (ArithmeticRawExponentBudget.exponent K e (Add B (Succ l))) (gain (lift_cost B K L) e)).
Proof.
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone.
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticAdditionOrder.right_monotone,successor_monotone;exact HL.
Defined.
Definition lift_cost_small G B K L : derives G (Le (numeral 6) (lift_cost B K L)).
Proof.
 eapply transitive;[|apply ArithmeticNumericEnvelopes.ambient_lower].
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition common_parent G h e i j : derives G
 (Le (gain (common h (Add i j)) e) (budget h e (Succ (Add i j)))).
Proof. apply monotone;eapply transitive;[|apply parent_cost].
 do 4 apply successor_right;apply reflexive. Defined.
Definition first_budget G h e i j : derives G
 (Le (budget h e i) (budget h e (Succ (Add i j)))).
Proof. eapply transitive;[apply first_child|apply common_parent]. Defined.
Definition second_budget G h e f i j (HF:derives G (Le f (gain h e))) : derives G
 (Le (budget h f j) (budget h e (Succ (Add i j)))).
Proof. eapply transitive;[apply second_child;exact HF|apply common_parent]. Defined.
Definition lift_budget G h e s (HS:derives G (Le (Succ Zero) s)) : derives G
 (Le (gain h e) (budget h e s)).
Proof. apply monotone;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 apply ArithmeticRawExponentBudget.factor_right;exact HS. Defined.
Definition first_reserve G h e i j C (HC:derives G (Le (budget h e (Succ (Add i j))) C)) : derives G (Le (budget h e i) C).
Proof. eapply transitive;[apply first_budget|exact HC]. Defined.
Definition second_reserve G h e f i j C (HF:derives G (Le f (gain h e)))
 (HC:derives G (Le (budget h e (Succ (Add i j))) C)) : derives G (Le (budget h f j) C).
Proof. eapply transitive;[apply second_budget;exact HF|exact HC]. Defined.
Definition input_reserve G h e s C (HC:derives G (Le (budget h e s) C)) : derives G (Le e C).
Proof. eapply transitive;[apply input_lower|exact HC]. Defined.
Definition lifted_reserve G h e s C (HS:derives G (Le (Succ Zero) s))
 (HC:derives G (Le (budget h e s) C)) : derives G (Le (gain h e) C).
Proof. eapply transitive;[apply lift_budget;exact HS|exact HC]. Defined.
Definition code_reserve G h e s C t (HC:derives G (Le (budget h e s) C))
 (HT:derives G (envelope (budget h e s) t)) : derives G (Le t (Exp C)).
Proof. eapply transitive;[|apply ArithmeticExponentLaws.monotone;exact HC].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact HT]. Defined.
End ArithmeticReplacementCodeBudget.
Print Assumptions ArithmeticReplacementCodeBudget.compose.
Print Assumptions ArithmeticReplacementCodeBudget.node.
Print Assumptions ArithmeticReplacementCodeBudget.lift_exponent.
Print Assumptions ArithmeticReplacementCodeBudget.second_reserve.
