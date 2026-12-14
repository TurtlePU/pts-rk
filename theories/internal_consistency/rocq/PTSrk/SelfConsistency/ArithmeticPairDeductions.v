(** Bounds and injectivity of the ORIGINAL polynomial pair_term, proved in EA.
    No native pairing theorem or arithmetic truth is used as deduction data. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
  ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation ArithmeticProductComparison ArithmeticDigitBounds ArithmeticTreeCodes.
Module ArithmeticPairDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionAssociativity.ArithmeticAdditionAssociativity
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition square_lower G t : derives G (Le t (Mul t t)).
Proof.
  eapply or_elim;[apply discrete,zero| |].
  - eapply left_equality;[apply here|apply zero].
  - apply product_lower,here.
Defined.
Definition tag_margin G t : derives G (Le (Succ t) (Add (numeral 32) t)).
Proof.
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply left_successor|].
    apply successor,ArithmeticAdditionOrder.left_zero.
  - apply ArithmeticAdditionOrder.left_monotone.
    change (derives G (Le (Succ Zero) (Succ (numeral 31))));apply successor_monotone,zero.
Defined.
Definition left_bound G x y : derives G (Le (Succ x) (pair_term x y)).
Proof.
  unfold pair_term;eapply transitive;[|apply extend_right].
  eapply transitive;[|apply tag_margin].
  apply successor_monotone;eapply transitive;[apply extend_right|apply square_lower].
Defined.
Definition right_bound G x y : derives G (Le (Succ y) (pair_term x y)).
Proof.
  unfold pair_term;eapply transitive;[|apply extend_right].
  eapply transitive;[|apply tag_margin].
  apply successor_monotone;eapply transitive;[apply extend_left|apply square_lower].
Defined.
Definition tag_bound G x y : derives G (Le (numeral 32) (pair_term x y)).
Proof. unfold pair_term;eapply transitive;apply extend_right. Defined.
Definition ordered G x y u v (H:derives G (Le (Succ (Add x y)) (Add u v))) :
  derives G (Le (Succ (pair_term x y)) (pair_term u v)).
Proof.
  pose proof (ArithmeticProductComparison.square_gap G (Add x y) (Add u v) H) as HS.
  assert (HM:derives G (Le (Succ (Add (Mul (Add x y) (Add x y)) x)) (Mul (Add u v) (Add u v)))).
  { eapply transitive;[|exact HS].
    apply successor_monotone,ArithmeticAdditionOrder.right_monotone,extend_right. }
  unfold pair_term;eapply transitive;[|apply extend_right].
  eapply left_equality.
  - eapply ArithmeticEquality.transitivity;[apply arithmetic,addition_successor|].
    apply successor,symmetry,associative.
  - apply ArithmeticAdditionOrder.right_monotone;exact HM.
Defined.
Definition incompatible G x y u v (E:derives G (Eq (pair_term x y) (pair_term u v)))
  (H:derives G (Le (Succ (Add x y)) (Add u v))) : derives G Bot.
Proof.
  eapply imp_elim;[apply successor_impossible|].
  eapply right_equality;[apply symmetry;exact E|apply ordered;exact H].
Defined.
Definition sums G x y u v (E:derives G (Eq (pair_term x y) (pair_term u v))) :
  derives G (Eq (Add x y) (Add u v)).
Proof.
  eapply or_elim;[apply compare| |].
  - eapply or_elim;[apply discrete,here|apply here|].
    apply false_elim;eapply incompatible;[apply under,under;exact E|apply here].
  - apply false_elim;eapply incompatible;[apply symmetry,under;exact E|apply here].
Defined.
Definition first G x y u v (E:derives G (Eq (pair_term x y) (pair_term u v))) : derives G (Eq x u).
Proof.
  pose proof (sums G x y u v E) as HS.
  apply (cancel_left G x u (Add (numeral 32) (Mul (Add x y) (Add x y)))).
  eapply ArithmeticEquality.transitivity;[exact E|].
  apply symmetry,addition_left,addition_right,multiplication;exact HS.
Defined.
Definition second G x y u v (E:derives G (Eq (pair_term x y) (pair_term u v))) : derives G (Eq y v).
Proof.
  pose proof (sums G x y u v E) as HS;pose proof (first G x y u v E) as HX.
  apply (cancel_left G y v x);eapply ArithmeticEquality.transitivity;[exact HS|].
  apply symmetry,addition_left;exact HX.
Defined.
Definition injective G x y u v : derives G (Imp (Eq (pair_term x y) (pair_term u v))
  (And (Eq x u) (Eq y v))).
Proof. apply imp_intro,and_intro;[eapply first|eapply second];apply here. Defined.
End ArithmeticPairDeductions.
Print Assumptions ArithmeticPairDeductions.left_bound.
Print Assumptions ArithmeticPairDeductions.right_bound.
Print Assumptions ArithmeticPairDeductions.injective.
