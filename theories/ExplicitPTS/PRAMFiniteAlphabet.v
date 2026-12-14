From Stdlib Require Import List.
From PTSrk.ExplicitPTS Require Import RAMPortGraph.
Import ListNotations.
Set Universe Polymorphism.

(** A finite enumeration of both principal symbols determines the complete
    rule book and the alphabet of every possible replacement graph. *)
Section Finite.
Context {S:Set}(rules:S->S->option(graph@{Set Set Set Set} S nat))(principals:list S).
Fixpoint term_symbols {A:Set}(t:term S A):list S:=
 match t with var _=>[]|node s xs=>s::flat_map term_symbols xs end.
Fixpoint graph_symbols {A:Set}(g:graph S A):list S:=
 match g with empty=>[]|equation x y=>term_symbols x++term_symbols y
 |beside g h=>graph_symbols g++graph_symbols h|fresh b=>graph_symbols b end.
Definition rows p n:=match rules p n with Some g=>[(p,n,g)]|None=>[]end.
Definition book:=flat_map(fun p=>flat_map(rows p)principals)principals.
Definition alphabet:=principals++flat_map(fun r=>graph_symbols(snd r))book.

Hypothesis covers:forall p n g,rules p n=Some g->In p principals /\ In n principals.
Theorem lookup p n g:In(p,n,g)book <->rules p n=Some g.
Proof.
 split.
 - intros I;apply in_flat_map in I as [p'[_ I]];apply in_flat_map in I as [n'[_ I]];
   unfold rows in I;destruct(rules p' n')as [h|]eqn:R;cbn in I;[|contradiction].
   destruct I as [E|[]];inversion E;subst;exact R.
 - intro R;destruct(covers p n g R)as [P N];apply in_flat_map;exists p;split;[exact P|].
   apply in_flat_map;exists n;split;[exact N|];unfold rows;rewrite R;now left.
Qed.
Theorem installed p n g:rules p n=Some g->
 In p alphabet /\ In n alphabet /\ forall s,In s(graph_symbols g)->In s alphabet.
Proof.
 intro R;destruct(covers _ _ _ R)as [P N];split;[apply in_or_app;auto|split;[apply in_or_app;auto|]].
 intros s I;apply in_or_app;right;apply in_flat_map;exists(p,n,g);split;[apply lookup;exact R|exact I].
Qed.
End Finite.
