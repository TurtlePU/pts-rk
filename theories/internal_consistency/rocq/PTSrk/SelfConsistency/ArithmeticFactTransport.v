(** Pointwise equality transport for arbitrary literal call arities. Proof
    data are a typed list, so no Prop-to-Type elimination or equality oracle
    is introduced when constructing the arithmetic deduction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticCheckerProgram ArithmeticCallCongruence ArithmeticCheckerFacts.
Module ArithmeticFactTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Fixpoint fields G xs ys : Type:=match xs,ys with
|[],[]=>unit|x::xs,y::ys=>(derives G (Eq x y)*fields G xs ys)%type|_,_=>Empty_set end.
Definition tuple_equal xs : forall ys G,fields G xs ys->derives G (Eq (tuple_term xs) (tuple_term ys)).
Proof. induction xs;intros [|y ys] G H;try destruct H;cbn [tuple_term].
  - apply eq_reflexivity.
  - apply pair_equal;[exact d|apply IHxs;exact f]. Defined.
Definition call_equal G op xs ys (H:fields G xs ys) : derives G (Eq (invoke op xs) (invoke op ys)).
Proof. unfold invoke;apply pair_equal;[apply eq_reflexivity|apply tuple_equal;exact H]. Defined.
Definition transport G T n op xs ys (HE:fields G xs ys) (HF:derives G (fact T n op xs)) : derives G (fact T n op ys).
Proof. eapply fact_equal;[apply call_equal;exact HE|exact HF]. Defined.
End ArithmeticFactTransport.
Print Assumptions ArithmeticFactTransport.transport.
