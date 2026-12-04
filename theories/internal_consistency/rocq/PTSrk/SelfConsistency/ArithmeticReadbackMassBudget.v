(** A linear input-mass factor preserves slack through same-work wrappers.
    Callback logarithms compose algebraically; no iterated numerical envelope
    or variable-base power is needed. These are actual EA deductions. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder
 ArithmeticProductComparison ArithmeticDigitBounds ArithmeticExponentLaws ArithmeticTreeCodes
 ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticReadbackMassDegree.
Module ArithmeticReadbackMassBudget.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticReadbackMassDegree.ArithmeticReadbackMassDegree.

Definition weight l w:=Exp (Mul l (degree w)).
Definition bound l w s:=Mul s (weight l w).
Definition child_log l a b:=Mul l (callback a b).
Lemma weight_rename l w f : rename_term f (weight l w)=weight (rename_term f l) (rename_term f w).
Proof. reflexivity. Qed.
Lemma weight_subst l w f : subst_term f (weight l w)=weight (subst_term f l) (subst_term f w).
Proof. reflexivity. Qed.
Lemma bound_rename l w s f : rename_term f (bound l w s)=bound (rename_term f l) (rename_term f w) (rename_term f s).
Proof. reflexivity. Qed.
Lemma bound_subst l w s f : subst_term f (bound l w s)=bound (subst_term f l) (subst_term f w) (subst_term f s).
Proof. reflexivity. Qed.
Lemma child_log_rename l a b f : rename_term f (child_log l a b)=child_log (rename_term f l) (rename_term f a) (rename_term f b).
Proof. reflexivity. Qed.
Lemma child_log_subst l a b f : subst_term f (child_log l a b)=child_log (subst_term f l) (subst_term f a) (subst_term f b).
Proof. reflexivity. Qed.
Definition weight_positive G l w : derives G (Le (Succ Zero) (weight l w)).
Proof. apply ArithmeticDigitBounds.positive. Defined.
Definition weight_input G l w : derives G (Le (Exp l) (weight l w)).
Proof. apply ArithmeticExponentLaws.monotone,factor_right,positive. Defined.
Definition weight_monotone G l m w v (HL:derives G (Le l m)) (HW:derives G (Le w v)) :
 derives G (Le (weight l w) (weight m v)).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticProductComparison.monotone;[exact HL|apply monotone;exact HW]. Defined.
Definition bound_monotone G l m w v s t (HL:derives G (Le l m))
 (HW:derives G (Le w v)) (HS:derives G (Le s t)) : derives G (Le (bound l w s) (bound m v t)).
Proof. apply ArithmeticProductComparison.monotone;[exact HS|apply weight_monotone;assumption]. Defined.
Definition input_bound G l w s : derives G (Le s (bound l w s)).
Proof. apply factor_right,weight_positive. Defined.
Definition environment_bound G l w s b (HS:derives G (Le (Succ Zero) s))
 (HB:derives G (Le b (Exp l))) : derives G (Le b (bound l w s)).
Proof.
 eapply transitive;[exact HB|].
 eapply transitive;[apply weight_input|apply ArithmeticDigitBounds.product_lower;exact HS].
Defined.
Definition scale_sum G l a b : derives G (Eq
 (Mul (Exp (Mul l a)) (Exp (Mul l b))) (Exp (Mul l (Add a b)))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential,symmetry,ArithmeticMultiplicationLaws.distribute_right.
Defined.
Definition input_exponent G l w s (HS:derives G (Le s (Exp l))) :
 derives G (Le (bound l w s) (Exp (Mul l (Succ (degree w))))).
Proof.
 eapply transitive;[apply ArithmeticProductComparison.left_monotone;exact HS|].
 eapply right_equality;[|apply reflexive].
 eapply ArithmeticEquality.transitivity;[apply symmetry,ArithmeticExponentLaws.sum|].
 apply exponential;eapply ArithmeticEquality.transitivity;[apply ArithmeticAdditionOrder.commutative|].
 apply symmetry;apply arithmetic,multiplication_successor.
Defined.
Definition common_left G l a b s x (HS:derives G (Le s (Exp l)))
 (HX:derives G (Le x (bound l a s))) : derives G (Le x (Exp (child_log l a b))).
Proof.
 eapply transitive;[exact HX|].
 eapply transitive;[apply input_exponent;exact HS|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,callback_left.
Defined.
Definition common_right G l a b s y (HS:derives G (Le s (Exp l)))
 (HY:derives G (Le y (bound l b s))) : derives G (Le y (Exp (child_log l a b))).
Proof.
 eapply transitive;[exact HY|].
 eapply transitive;[apply input_exponent;exact HS|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,callback_right.
Defined.
Definition child_log_lower G l a b : derives G (Le l (child_log l a b)).
Proof. apply factor_right,callback_positive. Defined.
Definition callback_weights G l a b c : derives G (Eq
 (Mul (weight l a) (weight (child_log l a b) c))
 (Exp (Mul l (Add (degree a) (Mul (callback a b) (degree c)))))).
Proof.
 unfold weight,child_log;eapply ArithmeticEquality.transitivity.
 - apply multiplication_right,exponential,ArithmeticMultiplicationLaws.associative.
 - apply scale_sum.
Defined.
Definition application_bound G l a b c s x out
 (HX:derives G (Le x (bound l a s)))
 (HO:derives G (Le out (bound (child_log l a b) c x))) :
 derives G (Le out (bound l (Succ (Add (Add a b) c)) s)).
Proof.
 eapply transitive;[exact HO|].
 eapply transitive;[apply ArithmeticProductComparison.left_monotone;exact HX|].
 eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
 apply ArithmeticMultiplicationOrder.right_monotone.
 eapply left_equality;[apply symmetry,callback_weights|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,application.
Defined.
Definition gap G l w s delta out extra
 (HO:derives G (Le out (bound l w s)))
 (HE:derives G (Le extra (bound l w delta))) :
 derives G (Le (Add extra out) (bound l w (Add delta s))).
Proof.
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply ArithmeticAdditionOrder.monotone;assumption.
Defined.
Definition constant_floor G l w (HL:derives G (Le (numeral 8) l)) :
 derives G (Le (numeral 256) (weight l w)).
Proof.
 eapply left_equality;[exact (ArithmeticNumeralExponent.power 8 G)|].
 eapply transitive;[apply ArithmeticExponentLaws.monotone;exact HL|apply weight_input].
Defined.
Definition wrapper G l w s delta out extra
 (HL:derives G (Le (numeral 8) l)) (HO:derives G (Le out (bound l w s)))
 (HE:derives G (Le extra (Mul delta (numeral 256)))) :
 derives G (Le (Add extra out) (bound l w (Add delta s))).
Proof.
 apply gap;[exact HO|];eapply transitive;[exact HE|].
 apply ArithmeticMultiplicationOrder.right_monotone,constant_floor;exact HL.
Defined.
Definition child_resource G l a b c C
 (HC:derives G (Le (Mul l (degree (Succ (Add (Add a b) c)))) C)) :
 derives G (Le (Mul (child_log l a b) (degree c)) C).
Proof.
 eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.associative|].
 eapply transitive;[|exact HC].
 apply ArithmeticMultiplicationOrder.right_monotone.
 eapply transitive;[|apply application].
 eapply right_equality;[apply ArithmeticAdditionOrder.commutative|].
 apply ArithmeticAdditionCancellation.extend_right.
Defined.
Definition child_log_bound G l a b c C
 (HC:derives G (Le (Mul l (degree (Succ (Add (Add a b) c)))) C)) :
 derives G (Le (child_log l a b) C).
Proof.
 eapply transitive;[apply factor_right,positive|].
 apply (child_resource G l a b c C HC).
Defined.
Definition global_bound G l w s C
 (HS:derives G (Le s (Exp l))) (HC:derives G (Le (Mul l (degree w)) C)) :
 derives G (Le (bound l w s) (Exp (Add C C))).
Proof.
 eapply transitive;[apply input_exponent;exact HS|].
 apply ArithmeticExponentLaws.monotone.
 eapply transitive.
 - apply ArithmeticMultiplicationOrder.right_monotone,input_degree.
 - eapply left_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
   apply ArithmeticAdditionOrder.monotone;exact HC.
Defined.
Definition pair_bound G l w a b x y
 (HX:derives G (Le x (bound l w a))) (HY:derives G (Le y (bound l w b))) :
 derives G (Le (Succ (Add x y)) (bound l w (Succ (Add a b)))).
Proof.
 eapply left_equality;[apply ArithmeticExponentLaws.addition_one|].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.successor_left|].
 apply ArithmeticAdditionOrder.monotone;[|apply weight_positive].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.distribute_left|].
 apply ArithmeticAdditionOrder.monotone;assumption.
Defined.
Definition weight_square G l w : derives G (Le
 (Mul (weight l w) (weight l w)) (weight l (Succ w))).
Proof.
 eapply left_equality;[apply symmetry,scale_sum|].
 apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone.
 eapply left_equality;[apply twice|].
 eapply right_equality;[apply symmetry,step|].
 apply ArithmeticProductComparison.left_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.
Definition weight_double G l w (HL:derives G (Le (numeral 8) l)) :
 derives G (Le (Add (weight l w) (weight l w)) (weight l (Succ w))).
Proof.
 eapply left_equality;[apply twice|].
 eapply transitive;[|apply weight_square].
 apply ArithmeticProductComparison.left_monotone.
 eapply transitive with (t:=numeral 256);[apply ArithmeticNumeralDeductions.order;lia|apply constant_floor;exact HL].
Defined.
Definition absorb G l w s x y (HL:derives G (Le (numeral 8) l))
 (HX:derives G (Le x (bound l w s))) (HY:derives G (Le y (bound l w s))) :
 derives G (Le (Add x y) (bound l (Succ w) s)).
Proof.
 eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact HX|exact HY]|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.distribute_right|].
 apply ArithmeticMultiplicationOrder.right_monotone,weight_double;exact HL.
Defined.
Definition subcall_resource G l w v C (HW:derives G (Le v w))
 (HC:derives G (Le (Mul l (degree w)) C)) : derives G (Le (Mul l (degree v)) C).
Proof.
 eapply transitive;[|exact HC].
 apply ArithmeticMultiplicationOrder.right_monotone,monotone;exact HW.
Defined.
End ArithmeticReadbackMassBudget.
