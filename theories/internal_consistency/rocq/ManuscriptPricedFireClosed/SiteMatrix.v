(** The incoming application, its two real children, the four original
    elimination premises, and the four rows in the physical degree table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require HitTyping.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPricedFire Require Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation node:=HitTyping.app_cert.
Local Abbreviation prod:=HitTyping.product.
Local Abbreviation ap:=TypingProgram.ap.
Definition all_of xs:=fold_right And (Eq Zero Zero) xs.
Lemma select G xs i A (at_i:nth_error xs i=Some A)(row:derives G(all_of xs)):derives G A.
Proof. revert i at_i;induction xs as [|a t ih];intros [|i] at_i;try discriminate.
 - injection at_i as <-;exact(and_left _ _ _ row).
 - exact(ih(and_right _ _ _ row)i at_i).
Qed.
Definition clauses (e a t:env):=[
 HitTyping.incoming e(a 0)(a 1)(a 2)(node a)(ap(a 7)(a 8))(ap(t 0)(t 1))(a 14)(a 12);
 HitTyping.incoming e(a 0)(a 1)(a 2)(a 9)(a 7)(t 0)(prod a)(a 13);
 HitTyping.incoming e(a 0)(a 1)(a 2)(a 10)(a 8)(t 1)(a 5)(a 11);
 fact(e 11)(Succ(e 10))Natural[a 3;a 11]; fact(e 11)(Succ(e 10))Natural[a 4;a 12];
 fact(e 11)(Succ(e 10))Maximum[Succ(a 11);a 12;a 13]; fact(e 11)(Succ(e 10))Substitute[Zero;a 8;a 6;a 14];
 HitTyping.pass e(ap(a 7)(a 8))(ap(t 0)(t 1))(t 6)(t 7)(t 10);
 HitTyping.pass e(a 7)(t 0)(t 2)(t 3)(t 8);HitTyping.pass e(a 8)(t 1)(t 4)(t 5)(t 9);
 HitTyping.link e(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(Succ Zero)].
Definition input e a t:=all_of(clauses e a t).
Lemma unpack G e a t (row:derives G(input e a t)):Frame.hit G e a t.
Proof.
 pose(get:=fun i A (at_i:nth_error(clauses e a t)i=Some A)=>select G _ i A at_i row).
 constructor;[exact(get 0 _ eq_refl)|exact(get 1 _ eq_refl)|exact(get 2 _ eq_refl)| |
 exact(get 7 _ eq_refl)|exact(get 8 _ eq_refl)|exact(get 9 _ eq_refl)|exact(get 10 _ eq_refl)].
 intros [|[|[|[|i]]]] op xs at_i.
 - injection at_i as <- <-;exact(get 3 _ eq_refl).
 - injection at_i as <- <-;exact(get 4 _ eq_refl).
 - injection at_i as <- <-;exact(get 5 _ eq_refl).
 - injection at_i as <- <-;exact(get 6 _ eq_refl).
 - destruct i;discriminate.
Qed.
Lemma pack G e a t (site:Frame.hit G e a t):derives G(input e a t).
Proof.
 destruct site as [whole op arg orig run left right fire];unfold input,all_of,clauses;cbn [fold_right].
 repeat first[assumption|exact(orig 0 _ _ eq_refl)|exact(orig 1 _ _ eq_refl)|exact(orig 2 _ _ eq_refl)|
  exact(orig 3 _ _ eq_refl)|apply eq_reflexivity|apply and_intro].
Qed.
Lemma small e a t:bounded(input e a t).
Proof. unfold input,clauses,all_of;cbn [fold_right].
 do 3(apply bounded_and;[apply bounded_and;apply fact_bounded|]).
 do 8(apply bounded_and;[apply fact_bounded|]);apply bounded_eq.
Qed.
Print Assumptions unpack.
