(** Evaluate a separation predicate on a fixed reference interpretation.
    The observer's unique rank is recovered internally; the external
    parameters are the actual free assignment, in their original order. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Stopped.
From ClosedGen Require Physical.
From RankCut Require Names Arithmetic.
From RankExt Require Gate.
From RankPrefix Require Bank Policy Bounded.
From RankFragment Require Observer.
From RankFragment Require Import Reading Quote Tuple Reference.
Import FirstOrder FunctionalSyntax ListNotations.
Local Notation "'sh' x":=(trename fsucc x)(at level 10).
Local Notation "'zv'":=(variable fzero).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Definition parameters {n}(xs:list(term n))j:name n:=(Physical.rho xs(j+j),Physical.rho xs(S(j+j))).
Definition body {n} menu p (x h:term n) xs:=at_name menu(L.push(x,h)(parameters xs))p.
Lemma body_sub {n m} menu p(s:Fin n->term m) x h xs:
 fsubst s(body menu p x h xs)=body menu p(tsubst s x)(tsubst s h)(map(tsubst s)xs).
Proof. apply Reading.sub;intros [|i];[reflexivity|].
 unfold parameters,L.push,map_pair;cbn [fst snd];rewrite !Physical.rho_map by reflexivity;reflexivity.
Qed.
Definition property (p:H.formula):Tuple.property.
Proof. refine {|Tuple.value:=fun n x xs=>body [] p x(Physical.rho xs 0)(tl xs)|}.
 intros n m f x xs;destruct xs as[|h xs];cbn [tl map Physical.rho];rewrite body_sub;reflexivity.
Defined.
Definition code p k:=Observer.code(property p)k.
Definition admitted {n} G menu xs:=valid G menu (@parameters n xs).
Lemma names {n} G menu(x h:term n)xs (nm:derives G(Bank.name menu x h))(ok:admitted G menu xs):
 valid G menu (L.push(x,h)(parameters xs)).
Proof. intros [|i];[exact nm|apply ok]. Qed.
Theorem to_bit {n} G menu t(x h:term n) xs (cl:derives G(Virtual.closed Stopped.law))
 (nm:derives G(Bank.name menu x h))(safe:Tuple.safe G xs)(args:admitted G menu xs)
 (row:derives G(body menu (Bounded.formula_of t)x h xs)):
 derives G(Policy.meaning(code (Bounded.formula_of t)(length xs))x(Physical.pack xs)).
Proof.
 unfold code;rewrite Observer.expansion;apply Tuple.put;[exact cl|exact safe|];change(derives G(Observer.observes (property (Bounded.formula_of t))x xs)).
 apply(Observer.write_rank _ menu _ _ h _ nm);pose(v:=names _ menu _ _ _ nm args).
 apply(Reference.transfer t _ menu [] _ v (fun i=>baseline _ menu _ _ (v i)) row).
Qed.
Theorem from_bit {n} G menu t(x h:term n) xs (cl:derives G(Virtual.closed Stopped.law))
 (nm:derives G(Bank.name menu x h))(safe:Tuple.safe G xs)(args:admitted G menu xs)
 (bit:derives G(Policy.meaning(code (Bounded.formula_of t)(length xs))x(Physical.pack xs))):
 derives G(body menu (Bounded.formula_of t)x h xs).
Proof.
 unfold code in bit;rewrite Observer.expansion in bit;pose(obs:=Tuple.unpack _ _ xs cl safe x [] bit).
 pose(v:=names _ menu _ _ _ nm args).
 apply(Reference.transfer t _ [] menu _ (fun i=>baseline _ menu _ _ (v i)) v).
 exact(Observer.read_rank _ menu _ _ _ _ nm obs).
Qed.
Print Assumptions to_bit.
Print Assumptions from_bit.
