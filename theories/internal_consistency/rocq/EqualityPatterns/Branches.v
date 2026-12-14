From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From Hw Require Import Syntax Theories TheoryHilbertContext.
From EqualityPatterns Require Import Patterns Logic.
Import ListNotations.
Unset Implicit Arguments.
Section Split.
Variable T:theory.
Local Abbreviation D := (theory_context_derives T).
Definition represents G xs n (v:nat->nat) := forall i j,i<n -> j<n ->
 D G(lit (nth i xs 0=?nth j xs 0)(eqv(v i)(v j))).
Lemma moving G H xs n v (inc:incl G H)(rep:represents G xs n v):represents H xs n v.
Proof. intros i j a b;eapply lift;[apply rep;assumption|assumption]. Qed.
Lemma extend n xs v G c (rep:represents G xs n (fun i=>v(S i)))
 (first:forall i,i<n->D G(lit(c=?nth i xs 0)(eqv(v 0)(v(S i))))):
 represents G (c::xs)(S n)v.
Proof.
 intros [|i] [|j] l r;cbn [nth].
 - rewrite Nat.eqb_refl;apply refl.
 - apply first;lia.
 - rewrite Nat.eqb_sym;apply flip,first;lia.
 - apply rep;lia.
Qed.
Lemma choose n xs v q (wf:formula_wf T q=true)(mem:In xs(rows n)) :
 forall k G,k<=n->represents G xs n(fun i=>v(S i))->
 (forall i,k<=i<n->D G(Not(eqv(v 0)(v(S i))))) ->
 (forall H c,c<=n->represents H(c::xs)(S n)v->D H q) -> D G q.
Proof.
 destruct(@row_size _ _ mem)as [len cap].
 induction k as [|k ih];intros G bound rep prev go.
 - apply(go G n);[lia|]. apply extend;auto. intros i hi;rewrite (proj2(Nat.eqb_neq n (nth i xs 0)) ltac:(specialize(cap i hi);lia));apply prev;lia.
 - apply (split_case T G (eqv(v 0)(v(S k))) q eq_refl wf).
   + apply (go _ (nth k xs 0));[specialize(cap k ltac:(lia));lia|].
     apply extend;[eapply (moving G);[intros ? ?;now right|exact rep]|]. intros i hi.
     eapply relay;[apply top;reflexivity|apply push,rep;lia].
   + eapply ih;[lia|eapply (moving G);[intros ? ?;now right|exact rep]| |exact go].
     intros i range;destruct(Nat.eq_dec i k)as [->|ne];[apply top;reflexivity|apply push,prev;lia].
Qed.
Theorem enumerate n : forall v q,formula_wf T q=true ->
 (forall G xs,In xs(rows n)->represents G xs n v->D G q) -> D [] q.
Proof.
 induction n as [|n ih];intros v q wf go.
 - apply(go [] []);[now left|intros i j bad;lia].
 - apply(ih(fun i=>v(S i))q wf);intros G xs mem rep.
   apply(choose n xs v q wf mem n G);[lia|exact rep|intros;lia|].
   intros H c paid all;apply(go H(c::xs));[now apply extend_row|exact all].
Qed.
End Split.
Print Assumptions enumerate.
