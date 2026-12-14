(** EA discrimination and injectivity for the original tree constructors. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder ArithmeticTreeCodes ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticCallBounds.
Module ArithmeticTreeDeductions.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallBounds.ArithmeticCallBounds.
Definition numeral_order n : forall m,n<=m->forall G,derives G (Le (numeral n) (numeral m)).
Proof. induction n;intros [|m] H G;cbn [numeral];try apply zero.
  - exfalso;lia.
  - apply successor_monotone,IHn;lia.
Defined.
Definition pair_small G x y i (HI:i<32) (E:derives G (Eq (pair_term x y) (numeral i))) : derives G Bot.
Proof.
  eapply imp_elim;[apply successor_impossible|].
  eapply transitive;[apply (numeral_order (S i) 32);lia|].
  eapply right_equality;[exact E|apply tag_bound].
Defined.
Definition unary_small G tag x i (HI:i<32) (E:derives G (Eq (unary tag x) (numeral i))) : derives G Bot.
Proof. eapply pair_small;[exact HI|exact E]. Defined.
Definition unary_distinct G tag tag' x y (H:tag_number tag<>tag_number tag')
  (E:derives G (Eq (unary tag x) (unary tag' y))) : derives G Bot.
Proof. eapply imp_elim;[apply numeral_distinct;exact H|eapply first;exact E]. Defined.
Definition unary_injective G tag x y (E:derives G (Eq (unary tag x) (unary tag y))) : derives G (Eq x y).
Proof. eapply second;exact E. Defined.
End ArithmeticTreeDeductions.
Print Assumptions ArithmeticTreeDeductions.pair_small.
Print Assumptions ArithmeticTreeDeductions.unary_injective.
