(** Restrict the existing cap obligation to positive total count by
    discharging zero total count from the literal pass in its receiver. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticOrderDeductions.
From ManuscriptRoundPropagation Require Import Actions.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptStableRound Require ZeroCount.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.

Theorem stable G p v b H q k s h x y c (site:derives G(local p v b H q k s h x y c))
 (none:derives G(Eq c Zero)):derives G(DegreeCaps.cap(b 6)(b 7)x y(p 5)k).
Proof.
 pose(models:=l _ _ _ (r _ _ _ site));pose(service:=r _ _ _ (r _ _ _ site)).
 pose(rows:=r _ _ _ service).
 eapply ZeroCount.lower;[exact(r _ _ _ (r _ _ _ (r _ _ _ models)))|exact(l _ _ _ service)|exact(l _ _ _ models)|
 exact(r _ _ _ (r _ _ _ (r _ _ _ rows)))|exact(l _ _ _ rows)|exact none].
Qed.

Definition lower_positive:=forall G p v b H q q' k s h x y c,prior G p v q k s h x y c->
 derives G(local p v b H q k s h x y c)->derives G(pair p b q' x y)->derives G(Le(Succ Zero)c)->
 derives G(DegreeCaps.cap(b 6)(b 7)x y(p 5)k).

Theorem sufficient (positive:lower_positive):Actions.lower_peak.
Proof.
 intros G p v b H q q' k s h x y c P site pairout.
 eapply or_elim;[exact(ArithmeticDiscreteOrder.discrete _ Zero c (ArithmeticOrderDeductions.zero _ _))| |].
 - eapply stable;[apply under;exact site|apply symmetry,here].
 - assert(lift:forall A,derives G A->derives (Le(Succ Zero)c::G) A)by(intros;apply under;assumption).
   destruct P as [earlier bm bw be w R S T W M X Y D].
   eapply positive;[|apply under;exact site|apply under;exact pairout|apply here].
   exact(Build_prior _ _ _ _ _ _ _ _ _ _ earlier(lift _ bm)(lift _ bw)(lift _ be)
     w R S T(lift _ W)(lift _ M)(lift _ X)(lift _ Y)(lift _ D)).
Qed.
Print Assumptions stable.
Print Assumptions sufficient.
