(** Strict recursion budgets for the literal readback workers. The existing
    mass bound also pays for raw operations on every recursive edge, including
    expansions whose semantic worker count is unchanged. All inequalities are
    deductions in the original EA calculus. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCallBounds ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison
 ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticNumeralExponent
 ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget ArithmeticReadbackMassLinear.
Module ArithmeticReadbackRecursionFuel.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree
 ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget.

Definition margin:=numeral 16.
Definition spend x:=Add margin x.
Lemma spend_rename x f : rename_term f (spend x)=spend (rename_term f x).
Proof. reflexivity. Qed.
Lemma spend_subst x f : subst_term f (spend x)=spend (subst_term f x).
Proof. reflexivity. Qed.

Definition coefficient_gap G a b (HB:derives G (Le (Succ Zero) b)) :
 derives G (Le (Succ (Mul a b)) (Mul (Succ a) b)).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
 apply ArithmeticAdditionOrder.right_monotone;exact HB.
Defined.
Definition positive_fuel G l w s (HS:derives G (Le (Succ Zero) s)) :
 derives G (Le (Succ Zero) (bound l w s)).
Proof. apply product_positive;[exact HS|apply weight_positive]. Defined.
Definition spend_scale G x (HX:derives G (Le (Succ Zero) x)) :
 derives G (Le (spend x) (Mul (numeral 256) x)).
Proof.
 eapply transitive with (t:=Mul (numeral 17) x).
 - eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
   apply ArithmeticAdditionOrder.left_monotone,factor_right;exact HX.
 - apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition mass_child G l w v s x
 (HL:derives G (Le (numeral 8) l)) (HW:derives G (Le v w))
 (HX:derives G (Le (Succ x) s)) :
 derives G (Le (spend (bound l v x)) (bound l w s)).
Proof.
 eapply transitive with (t:=spend (bound l w x)).
 - apply ArithmeticAdditionOrder.right_monotone,bound_monotone;
   [apply reflexive|exact HW|apply reflexive].
 - eapply transitive with (t:=Add (weight l w) (bound l w x)).
   + apply ArithmeticAdditionOrder.left_monotone.
     eapply transitive with (t:=numeral 256);
     [apply ArithmeticNumeralDeductions.order;lia|apply constant_floor;exact HL].
   + eapply left_equality.
     * eapply ArithmeticEquality.transitivity;
       [apply ArithmeticMultiplicationLaws.successor_left|apply ArithmeticAdditionOrder.commutative].
     * apply ArithmeticProductComparison.left_monotone;exact HX.
Defined.
Definition work_child G l w v s x
 (HL:derives G (Le (numeral 8) l)) (HW:derives G (Le (Succ v) w))
 (HS:derives G (Le x s)) (HX:derives G (Le (Succ Zero) x)) :
 derives G (Le (spend (bound l v x)) (bound l w s)).
Proof.
 eapply transitive;[apply spend_scale,positive_fuel;exact HX|].
 eapply transitive;[apply ArithmeticReadbackMassLinear.scale_step;exact HL|].
 apply bound_monotone;[apply reflexive|exact HW|exact HS].
Defined.
Definition callback_degree_gap G a b c : derives G (Le
 (Succ (Add (degree a) (Mul (callback a b) (degree c))))
 (degree (Succ (Add (Add a b) c)))).
Proof.
 eapply transitive;[apply successor_monotone,callback_polynomial;apply positive|].
 eapply transitive;[apply coefficient_gap,product_positive;[apply product_positive|];apply positive|].
 eapply right_equality.
 - apply symmetry;eapply ArithmeticEquality.transitivity;[apply ArithmeticReadbackMassDegree.step|].
   apply multiplication_right;eapply ArithmeticEquality.transitivity;[apply ArithmeticReadbackMassDegree.sum|].
   apply multiplication_left,ArithmeticReadbackMassDegree.sum.
 - apply ArithmeticProductComparison.left_monotone.
   change (derives G (Le (numeral 5) (numeral 16))).
   apply ArithmeticNumeralDeductions.order;lia.
Defined.
Definition scale_callback_weights G l a b c : derives G (Eq
 (Mul (Exp l) (Mul (weight l a) (weight (child_log l a b) c)))
 (Exp (Mul l (Succ (Add (degree a) (Mul (callback a b) (degree c))))))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply multiplication_right,callback_weights|].
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|].
 apply symmetry;apply arithmetic,multiplication_successor.
Defined.
Definition callback_scaled G l a b c s x
 (HX:derives G (Le x (bound l a s))) : derives G (Le
 (Mul (Exp l) (bound (child_log l a b) c x))
 (bound l (Succ (Add (Add a b) c)) s)).
Proof.
 eapply transitive.
 - apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticProductComparison.left_monotone;exact HX.
 - eapply left_equality.
   + apply symmetry;eapply ArithmeticEquality.transitivity.
     * apply multiplication_right,ArithmeticMultiplicationLaws.associative.
     * apply ArithmeticReadbackMassLinear.swap_factors.
   + apply ArithmeticMultiplicationOrder.right_monotone.
     eapply left_equality;[apply symmetry,scale_callback_weights|].
     apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,callback_degree_gap.
Defined.
Definition callback_child G l a b c s x
 (HL:derives G (Le (numeral 8) l))
 (HX:derives G (Le x (bound l a s))) (HP:derives G (Le (Succ Zero) x)) : derives G (Le
 (spend (bound (child_log l a b) c x))
 (bound l (Succ (Add (Add a b) c)) s)).
Proof.
 eapply transitive;[apply spend_scale,positive_fuel;exact HP|].
 eapply transitive;[|apply callback_scaled;exact HX].
 apply ArithmeticProductComparison.left_monotone.
 eapply left_equality;[exact (ArithmeticNumeralExponent.power 8 G)|].
 apply ArithmeticExponentLaws.monotone;exact HL.
Defined.
End ArithmeticReadbackRecursionFuel.
Print Assumptions ArithmeticReadbackRecursionFuel.mass_child.
Print Assumptions ArithmeticReadbackRecursionFuel.work_child.
Print Assumptions ArithmeticReadbackRecursionFuel.callback_child.
