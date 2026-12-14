(** Actual EA tuple projection and congruence at every literal call arity.
    Different tuple lengths are rejected by the original pair/zero distinction. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions
  ArithmeticCheckerProgram ArithmeticCallCongruence ArithmeticCheckerFacts.
Module ArithmeticCallArguments.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallCongruence.ArithmeticCallCongruence
  ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition tuple_argument xs : forall ys G i,derives G (Eq (tuple_term xs) (tuple_term ys))->
  derives G (Eq (nth i xs Zero) (nth i ys Zero)).
Proof.
  induction xs as [|x xs IH];intros [|y ys] G i E.
  - destruct i;apply eq_reflexivity.
  - apply false_elim;eapply pair_small with (i:=0);[lia|apply symmetry;exact E].
  - apply false_elim;eapply pair_small with (i:=0);[lia|exact E].
  - destruct i;cbn [nth];[eapply ArithmeticPairDeductions.first;exact E|].
    apply IH;eapply ArithmeticPairDeductions.second;exact E.
Defined.
Definition argument G op oq xs ys i (E:derives G (Eq (invoke op xs) (invoke oq ys))) :
  derives G (Eq (nth i xs Zero) (nth i ys Zero)).
Proof. apply tuple_argument;eapply ArithmeticPairDeductions.second;exact E. Defined.
Definition tuple_equal xs : forall ys G,length xs=length ys->
  (forall i,i<length xs->derives G (Eq (nth i xs Zero) (nth i ys Zero)))->
  derives G (Eq (tuple_term xs) (tuple_term ys)).
Proof.
  induction xs as [|x xs IH];intros [|y ys] G E H;try discriminate;[apply eq_reflexivity|].
  cbn [tuple_term];apply pair_equal;[apply (H 0);cbn;lia|].
  apply IH;[cbn [length] in E;lia|].
  intros i Hi;apply (H (S i));cbn [length];lia.
Defined.
Definition call_equal G op xs ys (E:length xs=length ys)
  (H:forall i,i<length xs->derives G (Eq (nth i xs Zero) (nth i ys Zero))) :
  derives G (Eq (invoke op xs) (invoke op ys)).
Proof. unfold invoke;apply pair_equal;[apply eq_reflexivity|apply tuple_equal;assumption]. Defined.
Definition facts_equal G T n op xs ys (E:length xs=length ys)
  (H:forall i,i<length xs->derives G (Eq (nth i xs Zero) (nth i ys Zero)))
  (HF:derives G (fact T n op xs)) : derives G (fact T n op ys).
Proof. eapply fact_equal;[exact (call_equal G op xs ys E H)|exact HF]. Defined.
Definition three_equal G T n op a b c x y z
  (HA:derives G (Eq a x)) (HB:derives G (Eq b y)) (HC:derives G (Eq c z))
  (HF:derives G (fact T n op [a;b;c])) : derives G (fact T n op [x;y;z]).
Proof. eapply (facts_equal G T n op [a;b;c] [x;y;z]);[reflexivity| |exact HF].
  intros [|[|[|i]]] Hi;cbn [nth];try assumption;cbn in Hi;exfalso;lia. Defined.
Definition four_equal G T n op a b c d x y z w
  (HA:derives G (Eq a x)) (HB:derives G (Eq b y)) (HC:derives G (Eq c z)) (HD:derives G (Eq d w))
  (HF:derives G (fact T n op [a;b;c;d])) : derives G (fact T n op [x;y;z;w]).
Proof. eapply (facts_equal G T n op [a;b;c;d] [x;y;z;w]);[reflexivity| |exact HF].
  intros [|[|[|[|i]]]] Hi;cbn [nth];try assumption;cbn in Hi;exfalso;lia. Defined.
End ArithmeticCallArguments.
Print Assumptions ArithmeticCallArguments.argument.
Print Assumptions ArithmeticCallArguments.call_equal.
Print Assumptions ArithmeticCallArguments.facts_equal.
