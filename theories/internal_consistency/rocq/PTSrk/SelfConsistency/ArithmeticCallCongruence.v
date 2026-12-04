(** Actual EA equality transport for literal call labels and finite membership. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticFiniteComprehension ArithmeticMemberPredicate.
Module ArithmeticCallCongruence.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Definition pair_equal G x y u v (HX:derives G (Eq x u)) (HY:derives G (Eq y v)) :
  derives G (Eq (pair_term x y) (pair_term u v)).
Proof. unfold pair_term;apply addition;[apply addition;[apply eq_reflexivity|apply multiplication;apply addition;assumption]|exact HX]. Defined.
Definition call_two_equal G op x y u v (HX:derives G (Eq x u)) (HY:derives G (Eq y v)) :
  derives G (Eq (invoke op [x;y]) (invoke op [u;v])).
Proof. unfold invoke;cbn [tuple_term];apply pair_equal;[apply eq_reflexivity|].
  apply pair_equal;[exact HX|apply pair_equal;[exact HY|apply eq_reflexivity]]. Defined.
Definition member_equal G T x y (HE:derives G (Eq x y)) (HM:derives G (member T x)) : derives G (member T y).
Proof. pose proof (eq_subst G x y (ArithmeticMemberPredicate.predicate T)) as D.
  rewrite !ArithmeticMemberPredicate.instance in D;exact (D HE HM). Defined.
End ArithmeticCallCongruence.
Print Assumptions ArithmeticCallCongruence.member_equal.
