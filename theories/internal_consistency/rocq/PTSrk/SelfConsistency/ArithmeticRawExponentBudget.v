(** A raw-code exponent which is affine in the input exponent. Structural
    depth and the context reserve pay for pairing; repeated operations need
    not apply a fresh numerical-code envelope to their own output. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticNumeralDeductions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticExponentialSlack
 ArithmeticBinaryConstructors ArithmeticShiftNodeEnvelopes ArithmeticCallBounds ArithmeticCheckerProgram.
Module ArithmeticRawExponentBudget.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.

Definition weight K s:=Exp (ArithmeticNumericEnvelopes.ambient (Add K s)).
Definition exponent K e s:=Mul (Succ e) (weight K s).
Definition result K e s t:=envelope (exponent K e s) t.
Lemma exponent_rename K e s f : rename_term f (exponent K e s)=exponent (rename_term f K) (rename_term f e) (rename_term f s).
Proof. reflexivity. Qed.
Lemma exponent_subst K e s f : subst_term f (exponent K e s)=exponent (subst_term f K) (subst_term f e) (subst_term f s).
Proof. reflexivity. Qed.
Lemma result_rename K e s t f : rename_formula f (result K e s t)=result (rename_term f K) (rename_term f e) (rename_term f s) (rename_term f t).
Proof. reflexivity. Qed.
Lemma result_subst K e s t f : subst_formula f (result K e s t)=result (subst_term f K) (subst_term f e) (subst_term f s) (subst_term f t).
Proof. reflexivity. Qed.
Definition successor_positive G e : derives G (Le (Succ Zero) (Succ e)).
Proof. apply successor_monotone,zero. Defined.
Definition factor_right G a b (HB:derives G (Le (Succ Zero) b)) : derives G (Le a (Mul a b)).
Proof. eapply right_equality;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticDigitBounds.product_lower;exact HB]. Defined.
Definition input_lower G K e s : derives G (Le e (exponent K e s)).
Proof. eapply transitive;[apply successor_right,reflexive|apply factor_right,ArithmeticDigitBounds.positive]. Defined.
Definition weight_lower G K e s : derives G (Le (weight K s) (exponent K e s)).
Proof. apply ArithmeticDigitBounds.product_lower,successor_positive. Defined.
Definition small G K e s : derives G (Le (numeral 5) (exponent K e s)).
Proof.
 eapply transitive;[|apply weight_lower].
 eapply transitive;[apply ArithmeticNumericEnvelopes.ambient_small|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition monotone G K e s t (HS:derives G (Le s t)) : derives G (Le (exponent K e s) (exponent K e t)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.right_monotone;exact HS. Defined.
Definition input G K e s t (HT:derives G (envelope e t)) : derives G (result K e s t).
Proof. eapply enlarge;[apply input_lower|exact HT]. Defined.
Definition successor_scaled G a b (HA:derives G (Le (Succ Zero) a)) :
 derives G (Le (Succ (Mul a b)) (Mul a (Succ b))).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply symmetry;apply arithmetic,multiplication_successor|].
 apply ArithmeticAdditionOrder.right_monotone;exact HA.
Defined.
Definition next_scaled G a b (HA:derives G (Le (Succ Zero) a)) :
 derives G (Le (ArithmeticPairEnvelope.next (Mul a b)) (Mul a (ArithmeticPairEnvelope.next b))).
Proof.
 unfold ArithmeticPairEnvelope.next.
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticAdditionOrder.monotone;apply successor_scaled;exact HA.
Defined.
Definition level_scaled k : forall G a b, derives G (Le (Succ Zero) a) ->
 derives G (Le (level k (Mul a b)) (Mul a (level k b))).
Proof. induction k;intros G a b HA;[apply reflexive|].
 eapply transitive;[apply next_monotone,IHk;exact HA|apply next_scaled;exact HA]. Defined.
Definition binary_step G K e s : derives G
 (Le (level 2 (exponent K e s)) (exponent K e (Succ s))).
Proof.
 eapply transitive;[apply level_scaled,successor_positive|].
 apply ArithmeticMultiplicationOrder.right_monotone.
 eapply transitive;[apply ArithmeticExponentialSlack.binary_exponential|].
 apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_four_gap.
 eapply right_equality;[apply symmetry;apply arithmetic,addition_successor|apply reflexive].
Defined.
Definition binary G q K e a b i j
 (HA:derives G (result K e i a)) (HB:derives G (result K e j b)) :
 derives G (result K e (Succ (Add i j)) (ArithmeticCheckerProgram.binary (ArithmeticBinaryConstructors.tag q) a b)).
Proof.
 eapply enlarge;[apply binary_step|].
 apply pair_envelope.
 - apply small_literal;[destruct q;cbn [ArithmeticBinaryConstructors.tag tag_number];lia|].
   eapply transitive;[apply small|apply next_increases].
 - apply pair_envelope.
   + eapply enlarge;[apply monotone,ArithmeticAdditionCancellation.extend_right|exact HA].
   + eapply enlarge;[apply monotone,ArithmeticDigitBounds.extend_left|exact HB].
Defined.
Definition variable_budget G K e s (HS:derives G (Le (Succ Zero) s)) :
 derives G (Le (ArithmeticPairEnvelope.next (ArithmeticNumericEnvelopes.ambient K)) (exponent K e s)).
Proof.
 eapply transitive;[apply ArithmeticExponentialSlack.next_numeric|].
 eapply transitive;[|apply weight_lower].
 apply ArithmeticExponentLaws.monotone,ArithmeticNumericSlack.ambient_strict.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone;exact HS].
Defined.
Definition child_first G n i j : derives G (Le (Add n i) (Add n (Succ (Add i j)))).
Proof. apply ArithmeticAdditionOrder.right_monotone,successor_right,ArithmeticAdditionCancellation.extend_right. Defined.
Definition child_second G q n i j : derives G (Le (Add (ArithmeticBinaryConstructors.next q n) j) (Add n (Succ (Add i j)))).
Proof. apply ArithmeticShiftNodeEnvelopes.middle_second. Defined.
Definition code_smaller G e x y (HX:derives G (Le x y)) (HY:derives G (envelope e y)) : derives G (envelope e x).
Proof. eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact HX|exact HY]. Defined.
Definition result_equal G K e s t u v (HS:derives G (Eq s t)) (HU:derives G (Eq u v))
 (HH:derives G (result K e s u)) : derives G (result K e t v).
Proof.
 pose proof (eq_subst G s t (result (shift_term K) (shift_term e) (Var 0) (shift_term u))) as H0.
 unfold inst in H0;rewrite !result_subst in H0;cbn [subst_term replace_zero] in H0;rewrite !instantiate_shift_term in H0.
 pose proof (H0 HS HH) as HK.
 pose proof (eq_subst G u v (result (shift_term K) (shift_term e) (shift_term t) (Var 0))) as H1.
 unfold inst in H1;rewrite !result_subst in H1;cbn [subst_term replace_zero] in H1;rewrite !instantiate_shift_term in H1.
 exact (H1 HU HK).
Defined.
End ArithmeticRawExponentBudget.
Print Assumptions ArithmeticRawExponentBudget.binary.
Print Assumptions ArithmeticRawExponentBudget.variable_budget.
