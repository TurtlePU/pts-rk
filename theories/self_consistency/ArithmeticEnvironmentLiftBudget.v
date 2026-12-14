(** One affine exponent budget for every binder depth. A depth certified by
    the actual source environment collapses this budget to a fixed polynomial. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticProductComparison ArithmeticMultiplicationLaws
 ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticRawExponentBudget
 ArithmeticNumericEnvelopes ArithmeticEnvironmentLengthBounds.
Module ArithmeticEnvironmentLiftBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope.
Definition budget e d:=ArithmeticRawExponentBudget.exponent Zero e (Add d d).
Definition result e d t:=envelope (budget e d) t.
Lemma budget_rename e d f : rename_term f (budget e d)=budget (rename_term f e) (rename_term f d).
Proof. reflexivity. Qed.
Lemma budget_subst e d f : subst_term f (budget e d)=budget (subst_term f e) (subst_term f d).
Proof. reflexivity. Qed.
Lemma result_rename e d t f : rename_formula f (result e d t)=result (rename_term f e) (rename_term f d) (rename_term f t).
Proof. reflexivity. Qed.
Lemma result_subst e d t f : subst_formula f (result e d t)=result (subst_term f e) (subst_term f d) (subst_term f t).
Proof. reflexivity. Qed.
Definition initial G e d t (HT:derives G (envelope e t)) : derives G (result e d t).
Proof. apply ArithmeticRawExponentBudget.input;exact HT. Defined.
Definition small G e d : derives G (Le (numeral 5) (budget e d)).
Proof. apply ArithmeticRawExponentBudget.small. Defined.
Definition doubled_successor G d : derives G (Eq (Add (Succ d) (Succ d)) (Succ (Succ (Add d d)))).
Proof.
 eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
 apply successor,ArithmeticSuccessorDeductions.left_successor.
Defined.
Definition budget_successor G e d : derives G (Eq (budget e (Succ d))
 (ArithmeticRawExponentBudget.exponent Zero e (Succ (Succ (Add d d))))).
Proof.
 unfold budget,ArithmeticRawExponentBudget.exponent,ArithmeticRawExponentBudget.weight,
 ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent.
 apply multiplication_right,exponential,multiplication_right,successor,addition_right,doubled_successor.
Defined.
Definition step_budget G e d : derives G (Le (level 3 (budget e d)) (budget e (Succ d))).
Proof.
 eapply right_equality;[apply symmetry,budget_successor|].
 eapply transitive with (t:=level 4 (budget e d));[apply next_increases|].
 change (derives G (Le (level 2 (level 2 (budget e d)))
 (ArithmeticRawExponentBudget.exponent Zero e (Succ (Succ (Add d d)))))).
 eapply transitive;[apply level_monotone,ArithmeticRawExponentBudget.binary_step|].
 apply ArithmeticRawExponentBudget.binary_step.
Defined.
Definition monotone G e d q (HD:derives G (Le d q)) : derives G (Le (budget e d) (budget e q)).
Proof. apply ArithmeticRawExponentBudget.monotone,ArithmeticAdditionOrder.monotone;exact HD. Defined.
Fixpoint power x k:=match k with 0=>Succ Zero|S k=>Mul (power x k) x end.
Lemma power_rename x k f : rename_term f (power x k)=power (rename_term f x) k.
Proof. induction k;cbn [power rename_term];rewrite ?IHk;reflexivity. Qed.
Lemma power_subst x k f : subst_term f (power x k)=power (subst_term f x) k.
Proof. induction k;cbn [power subst_term];rewrite ?IHk;reflexivity. Qed.
Definition power_monotone k : forall G x y,derives G (Le x y)->derives G (Le (power x k) (power y k)).
Proof. induction k;intros G x y H;cbn [power];[apply reflexive|apply ArithmeticProductComparison.monotone;[apply IHk|];exact H]. Defined.
Definition exponential_power k : forall G d,derives G (Eq (Exp (Mul (numeral k) d)) (power (Exp d) k)).
Proof.
 induction k;intros G d;cbn [numeral power].
 - eapply ArithmeticEquality.transitivity;[apply exponential,ArithmeticMultiplicationLaws.zero_left|apply arithmetic,exponent_zero].
 - eapply ArithmeticEquality.transitivity;[apply exponential,ArithmeticMultiplicationLaws.successor_left|].
   eapply ArithmeticEquality.transitivity;[apply ArithmeticExponentLaws.sum|apply multiplication_left,IHk].
Defined.
Definition polynomial e L:=Mul (Succ e) (power (Add (Mul L L) (Mul L L)) 16).
Lemma polynomial_rename e L f : rename_term f (polynomial e L)=polynomial (rename_term f e) (rename_term f L).
Proof. unfold polynomial;cbn [rename_term];rewrite power_rename;reflexivity. Qed.
Lemma polynomial_subst e L f : subst_term f (polynomial e L)=polynomial (subst_term f e) (subst_term f L).
Proof. unfold polynomial;cbn [subst_term];rewrite power_subst;reflexivity. Qed.
Definition collapse G e d L (HD:derives G (Le (Exp d) L)) : derives G (Le (budget e d) (polynomial e L)).
Proof.
 unfold budget,ArithmeticRawExponentBudget.exponent,ArithmeticRawExponentBudget.weight,
 ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent,polynomial.
 apply ArithmeticProductComparison.monotone;[apply reflexive|].
 eapply left_equality;[apply symmetry,exponential_power|].
 apply power_monotone.
 eapply left_equality;[apply symmetry;apply arithmetic,exponent_successor|].
 apply ArithmeticAdditionOrder.monotone;
 (eapply left_equality;[apply symmetry,exponential,ArithmeticAdditionOrder.left_zero|];
  eapply left_equality;[apply symmetry,ArithmeticExponentLaws.sum|];
  apply ArithmeticProductComparison.monotone;exact HD).
Defined.
Definition collapsed G e d L t (HD:derives G (Le (Exp d) L)) (HT:derives G (result e d t)) :
 derives G (envelope (polynomial e L) t).
Proof. eapply enlarge;[apply collapse;exact HD|exact HT]. Defined.
End ArithmeticEnvironmentLiftBudget.
Print Assumptions ArithmeticEnvironmentLiftBudget.step_budget.
Print Assumptions ArithmeticEnvironmentLiftBudget.collapse.
Print Assumptions ArithmeticEnvironmentLiftBudget.collapsed.
