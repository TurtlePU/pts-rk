(** The encoded product-rank operation is functional in the ORIGINAL
    syntax model. Numeric values and their original binary numeral codes are
    compared by proved EA deductions. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNaturalFunctionality
  ArithmeticNaturalInjectivity ArithmeticMaximumFunctionality.
Module ArithmeticProductRankFunctionality.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticNaturalFunctionality.ArithmeticNaturalFunctionality ArithmeticNaturalInjectivity.ArithmeticNaturalInjectivity
  ArithmeticMaximumFunctionality.ArithmeticMaximumFunctionality.
Definition product_rank_unique G W R a b c d i j k x y z (HM:derives G (model W R (Succ W)))
  (HA:derives G (fact R (Succ W) Natural [a;i])) (HB:derives G (fact R (Succ W) Natural [b;j]))
  (HC:derives G (fact R (Succ W) Natural [c;k])) (HM1:derives G (fact R (Succ W) Maximum [Succ i;j;k]))
  (HX:derives G (fact R (Succ W) Natural [a;x])) (HY:derives G (fact R (Succ W) Natural [b;y]))
  (HD:derives G (fact R (Succ W) Natural [d;z])) (HM2:derives G (fact R (Succ W) Maximum [Succ x;y;z])) :
  derives G (Eq c d).
Proof.
  pose proof (natural_unique G W R a i x HM HA HX) as EI.
  pose proof (natural_unique G W R b j y HM HB HY) as EJ.
  assert (EK:derives G (Eq k z)).
  { eapply maximum_unique;[exact HM|exact HM1|].
    eapply transport;[|exact HM2].
    split;[apply successor,symmetry;exact EI|split;[apply symmetry;exact EJ|split;[apply eq_reflexivity|exact tt]]]. }
  eapply natural_injective;[exact HM|exact HC|].
  eapply transport;[|exact HD].
  split;[apply eq_reflexivity|split;[apply symmetry;exact EK|exact tt]].
Defined.
End ArithmeticProductRankFunctionality.
Print Assumptions ArithmeticProductRankFunctionality.product_rank_unique.
