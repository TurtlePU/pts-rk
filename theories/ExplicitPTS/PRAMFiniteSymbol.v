From Stdlib Require Import List Bool.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortTrace RAMPortAlgebra RAMPortInjection PRAMPortSignature PRAMFiniteAlphabet.
Import ListNotations.
Set Universe Polymorphism.
(** A finite type with one position per list cell. *)
Fixpoint positions n:Set:=match n with 0=>Empty_set|S k=>option(positions k)end.
Fixpoint all_positions n:list(positions n):=match n with 0=>[]|S k=>None::map (@Some _)(all_positions k)end.
Lemma all_listed n:forall i:positions n,In i(all_positions n).
Proof. induction n as [|n IH];[intros []|intros [i|];cbn;[right;apply in_map,IH|auto]]. Qed.

Section Index.
Context {A:Set}(eqd:forall x y:A,{x=y}+{x<>y}).
Fixpoint select (xs:list A)(s:A):option(positions(length xs)):=match xs with
 |[]=>None|x::ys=>if eqd s x then Some None else option_map (@Some _) (select ys s)end.
Fixpoint element (xs:list A):positions(length xs)->A:=match xs as l return positions(length l)->A with
 |[]=>fun i=>match i with end|x::ys=>fun i=>match i with None=>x|Some j=>element ys j end end.
Lemma selected xs s:forall i,select xs s=Some i->element xs i=s.
Proof. induction xs as [|x xs IH];[discriminate|];cbn [select];destruct(eqd s x)as [->|N];
 [intros i H;now inversion H|];destruct(select xs s)as [j|]eqn:E;cbn [option_map];try discriminate;
 intros i H;inversion H;subst;apply IH,eq_refl. Qed.
Lemma listed xs s:In s xs->exists i,select xs s=Some i.
Proof. induction xs as [|x xs IH];[contradiction|];cbn [select In];destruct(eqd s x)as [->|N];[intros _;exists None;reflexivity|];
 intros [H|H];[congruence|];destruct(IH H)as [i I];rewrite I;exists(Some i);reflexivity. Qed.
End Index.

Section Compression.
Context {S:Set}(eqd:forall x y:S,{x=y}+{x<>y})(pool:list S)(pol:S->bool)(ar:S->nat)
 (rules:S->S->option(graph@{Set Set Set Set} S nat)).
Definition symbol:=(bool*option(positions(length pool)))%type.
Definition encode (s:S):symbol:=(pol s,select eqd pool s).
Definition positive (s:symbol):=fst s.
Definition arity(s:symbol):=match snd s with Some i=>ar(element pool i)|None=>0 end.
Definition table(p n:symbol):option(graph symbol nat):=
 match snd p,snd n with Some i,Some j=>if fst p && negb(fst n)
 then option_map(place encode)(rules(element pool i)(element pool j)) else None|_,_=>None end.
Definition indices:=[None]++map (@Some _)(all_positions(length pool)).
Definition labels:=flat_map(fun b=>map(fun i=>(b,i))indices)[true;false].
Lemma finite s:In s labels.
Proof. destruct s as [b i];apply in_flat_map;exists b;split;[destruct b;cbn;auto|apply in_map];
 destruct i as [i|];[right;apply in_map,all_listed|now left]. Qed.
Hypothesis known:forall p n g,rules p n=Some g->In p pool /\ In n pool /\ forall s,In s(graph_symbols g)->In s pool.
Variable K:nat.
Hypothesis correct:rules_well_formed pol ar rules K.
Lemma address s:In s pool->arity(encode s)=ar s.
Proof. intro I;destruct(listed eqd pool s I)as [i L];unfold arity,encode;cbn [snd];rewrite L,(selected eqd _ _ i L);reflexivity. Qed.
Lemma translated p n:table(encode p)(encode n)=option_map(place encode)(rules p n).
Proof.
 unfold table;cbn [encode fst snd];destruct(select eqd pool p)as [i|]eqn:I, (select eqd pool n)as [j|]eqn:J.
 - rewrite(selected eqd _ _ _ I),(selected eqd _ _ _ J);destruct(rules p n)as [g|]eqn:R.
   + destruct(correct p n g R)as [P[N _]];now rewrite P,N.
   + now destruct(pol p&&negb(pol n)).
 - destruct(rules p n)as [g|]eqn:R;[|reflexivity];destruct(known p n g R)as [_ [N _]];
   destruct(listed eqd _ _ N)as [j H];congruence.
 - destruct(rules p n)as [g|]eqn:R;[|reflexivity];destruct(known p n g R)as [P _];
   destruct(listed eqd _ _ P)as [i H];congruence.
 - destruct(rules p n)as [g|]eqn:R;[|reflexivity];destruct(known p n g R)as [P _];
   destruct(listed eqd _ _ P)as [i H];congruence.
Qed.
Lemma path {A:Set}g h d w:RAMPortTrace.path pol rules g d w h->
 RAMPortTrace.path positive table (@place S symbol encode A g)d w(place encode h).
Proof. induction 1;[constructor|eapply RAMPortTrace.step;[eapply disjoint_round;[reflexivity|apply translated|eassumption]|assumption]]. Qed.
Lemma term_interfaces {A:Set}(x:term S A):(forall s,In s(term_symbols x)->In s pool)->
 term_arity arity(rename encode x)=term_arity ar x.
Proof.
 induction x using terms;intro I;cbn [rename term_arity];[reflexivity|].
 rewrite length_map,address by(apply I;now left);f_equal.
 assert(Items:forall t,In t xs->forall q,In q(term_symbols t)->In q pool).
 { intros t T q Q;apply I;right;apply in_flat_map;exists t;auto. }
 clear I;induction H;[reflexivity|];cbn;rewrite H by(apply Items;now left);rewrite IHForall;
 [reflexivity|intros t T;apply Items;now right].
Qed.
Lemma interfaces {A:Set}(g:graph S A):(forall s,In s(graph_symbols g)->In s pool)->
 graph_arity arity(place encode g)=graph_arity ar g.
Proof.
 induction g;intro Q;cbn [place graph_arity graph_symbols]in *;[reflexivity| | |apply IHg,Q].
 - rewrite !term_interfaces;[reflexivity|intros s I;apply Q,in_or_app;right;exact I|intros s I;apply Q,in_or_app;now left].
 - rewrite IHg1,IHg2;[reflexivity|intros s I;apply Q,in_or_app;right;exact I|intros s I;apply Q,in_or_app;now left].
Qed.
Theorem signature:rules_well_formed positive arity table K.
Proof.
 intros [b [i|]] [d [j|]] rhs;cbn [table fst snd];try discriminate;destruct b,d;cbn;try discriminate;
 destruct(rules(element pool i)(element pool j))as [g|]eqn:R;try discriminate;
 intro E;inversion E;subst;destruct(correct _ _ _ R)as [_ [_ [F [B [Ar Z]]]]];
 destruct(known _ _ _ R)as [_ [_ Names]];cbn [positive arity fst snd];
 rewrite RAMPortInjection.boundary,bound_wires,allocation,interfaces by exact Names;repeat split;assumption || reflexivity.
Qed.
End Compression.
