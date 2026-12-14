(** Linear constructor accounting at an arbitrary positive scale. In the
    beta script, all four pairing nodes and both literal tags cost 43 units. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison
 ArithmeticExponentLaws ArithmeticDigitBounds ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticCheckerProgram
 ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget ArithmeticReadbackMassConstructors.
Module ArithmeticReadbackMassLinear.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree ArithmeticReadbackMassBudget.ArithmeticReadbackMassBudget
 ArithmeticReadbackMassConstructors.ArithmeticReadbackMassConstructors.

Definition weighted_pair G K a b x y (HK:derives G (Le (Succ Zero) K))
 (HX:derives G (Le x (Mul a K))) (HY:derives G (Le y (Mul b K))) :
 derives G (Le (join x y) (Mul (join a b) K)).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
 apply ArithmeticAdditionOrder.monotone;[|exact HK].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply ArithmeticAdditionOrder.monotone;assumption.
Defined.
Definition coefficient G K a b x y (HK:derives G (Le (Succ Zero) K))
 (HX:derives G (Le x (Mul (numeral a) K))) (HY:derives G (Le y (Mul (numeral b) K))) :
 derives G (Le (join x y) (Mul (numeral (S (a+b))) K)).
Proof.
 eapply right_equality;[apply multiplication_left,successor,ArithmeticNumeralDeductions.add|].
 apply weighted_pair;assumption.
Defined.
Definition one_coefficient G K x (HX:derives G (Le x K)) : derives G (Le x (Mul (numeral 1) K)).
Proof.
 eapply right_equality;[|exact HX].
 apply symmetry;eapply ArithmeticEquality.transitivity;[apply ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticMultiplicationLaws.one_right.
Defined.
Definition beta_mass a b c:=binary_mass (Succ (atom CConversion)) (binary_mass (Succ (atom SContract)) a b) c.
Lemma beta_mass_rename a b c f : rename_term f (beta_mass a b c)=beta_mass (rename_term f a) (rename_term f b) (rename_term f c).
Proof. reflexivity. Qed.
Lemma beta_mass_subst a b c f : subst_term f (beta_mass a b c)=beta_mass (subst_term f a) (subst_term f b) (subst_term f c).
Proof. reflexivity. Qed.
Definition beta_coefficient G K a b c (HK:derives G (Le (Succ Zero) K))
 (HA:derives G (Le a K)) (HB:derives G (Le b K)) (HC:derives G (Le c K)) :
 derives G (Le (beta_mass a b c) (Mul (numeral 43) K)).
Proof.
 change (derives G (Le (join (numeral 26) (join (join (numeral 10) (join a b)) c)) (Mul (numeral 43) K))).
 eapply (coefficient G K 26 16);[exact HK|apply factor_right;exact HK|].
 eapply (coefficient G K 14 1);[exact HK| |apply one_coefficient;exact HC].
 eapply (coefficient G K 10 3);[exact HK|apply factor_right;exact HK|].
 eapply (coefficient G K 1 1);[exact HK|apply one_coefficient;exact HA|apply one_coefficient;exact HB].
Defined.
Definition swap_factors G a b c : derives G (Eq (Mul a (Mul b c)) (Mul b (Mul a c))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
 eapply ArithmeticEquality.transitivity;[apply multiplication_left,ArithmeticMultiplicationLaws.commutative|].
 apply ArithmeticMultiplicationLaws.associative.
Defined.
Definition scale_step G l w s (HL:derives G (Le (numeral 8) l)) :
 derives G (Le (Mul (numeral 256) (bound l w s)) (bound l (Succ w) s)).
Proof.
 eapply left_equality;[apply symmetry,swap_factors|].
 apply ArithmeticMultiplicationOrder.right_monotone.
 eapply transitive;[|apply weight_square].
 apply ArithmeticProductComparison.left_monotone,constant_floor;exact HL.
Defined.
Definition beta_bound G l w s a b c
 (HL:derives G (Le (numeral 8) l)) (HS:derives G (Le (Succ Zero) s))
 (HA:derives G (Le a s)) (HB:derives G (Le b (Exp l))) (HC:derives G (Le c (bound l w s))) :
 derives G (Le (beta_mass a b c) (bound l (Succ w) s)).
Proof.
 eapply transitive with (t:=Mul (numeral 43) (bound l w s));[eapply (beta_coefficient G (bound l w s) a b c)|].
 - apply product_positive;[exact HS|apply weight_positive].
 - eapply transitive;[exact HA|apply input_bound].
 - apply environment_bound;assumption.
 - exact HC.
 - eapply transitive;[|apply scale_step;exact HL].
   apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition unary_absorb G l w q p
 (HL:derives G (Le (numeral 8) l)) (HP:derives G (Le (Succ Zero) p)) :
 derives G (Le (unary_mass (Succ (atom q)) p) (bound l w p)).
Proof.
 eapply transitive with (t:=Mul (numeral (S (S (tag_number q)+1))) p).
 - eapply (coefficient G p (S (tag_number q)) 1);[exact HP|apply factor_right;exact HP|].
   apply one_coefficient,reflexive.
 - eapply transitive with (t:=Mul (numeral 256) p).
   + apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order.
     pose proof (tag_bound q);lia.
   + eapply left_equality;[apply ArithmeticMultiplicationLaws.commutative|].
     apply ArithmeticMultiplicationOrder.right_monotone,constant_floor;exact HL.
Defined.
Definition function_mass p q:=binary_mass (Succ (atom CConversion)) (unary_mass (Succ (atom SAppLeft)) p) q.
Lemma function_mass_rename p q f : rename_term f (function_mass p q)=function_mass (rename_term f p) (rename_term f q).
Proof. reflexivity. Qed.
Lemma function_mass_subst p q f : subst_term f (function_mass p q)=function_mass (subst_term f p) (subst_term f q).
Proof. reflexivity. Qed.
Definition function_bound G l w z p b q
 (HL:derives G (Le (numeral 8) l)) (HZ:derives G (Le (Succ Zero) z))
 (HP:derives G (Le (Succ Zero) p)) (HQ:derives G (Le q (bound l w b))) :
 derives G (Le (function_mass p q) (bound l w (binary_mass z p b))).
Proof.
 apply pair_bound.
 - eapply transitive with (t:=weight l w).
   + eapply transitive with (t:=numeral 256);[change (derives G (Le (numeral 26) (numeral 256)));apply ArithmeticNumeralDeductions.order;lia|].
     apply constant_floor;exact HL.
   + apply ArithmeticDigitBounds.product_lower;exact HZ.
 - apply pair_bound;[apply unary_absorb;assumption|exact HQ].
Defined.
End ArithmeticReadbackMassLinear.
