(** One finite arithmetic diagram suffices for every pair in a prescribed
    finite rectangle. Each public specialization checks the same window. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ground Matrix Ladder Replay Search Observer Rule Sequent Ports Use Query Public.
Import E ListNotations.
Definition pairs upper bound := list_prod (seq 0 (S upper)) (seq 0 (S bound)).
Lemma within upper bound p w : In (p,w)(pairs upper bound) <-> p<=upper /\ w<=bound.
Proof.
 unfold pairs;split.
 - intro hi;apply in_prod_iff in hi as [a b];apply in_seq in a,b;lia.
 - intros [a b];apply in_prod;apply in_seq;lia.
Qed.
Definition test names ws q upper bound L :=
 forallb(fun pair=>verify(ledger names ws)(Query.matrix q)(fst pair)(snd pair)L)(pairs upper bound).
Lemma member names ws q upper bound p w L (hp:p<=upper)(hw:w<=bound) :
 test names ws q upper bound L=true ->
 verify(ledger names ws)(Query.matrix q)p w L=true.
Proof.
 unfold test;rewrite forallb_forall;intros all;apply(all (p,w));apply within;auto.
Qed.
Section Cover.
Variable em:forall P:Prop,P \/ ~P.
Variables (names:list sequent)(ws:list wire)(laws:writable names ws)(q:Query.query)(upper bound:nat).
Definition common : {L|test names ws q upper bound L=true}.
Proof.
 apply Search.choose;pose(uv:=pairs upper bound).
 pose(mid:=map(fun pw:nat*nat=>(dom,extend(fst pw)zero_env))uv).
 pose(low:=flat_map(fun pw:nat*nat=>let v:=Observation.environment(fst pw)(snd pw)in
   [(dom,v);(scoped(Query.matrix q),v)])uv).
 destruct(at_three em (Nat.max upper bound)[(ledger names ws,zero_env)]mid low)
 as [r [s [l [rp [sp [root [one two]]]]]]].
 exists(r::s::l);unfold test;rewrite forallb_forall;intros [p w] seen.
 pose proof(proj1(within _ _ _ _) seen)as [hp hw].
 assert(d1:In (dom,extend p zero_env)mid).
 { unfold mid;apply in_map_iff;exists(p,w);auto. }
 assert(d2:In(dom,Observation.environment p w)low).
 { unfold low;apply in_flat_map;exists(p,w);split;[exact seen|left;reflexivity]. }
 assert(mat:In(scoped(Query.matrix q),Observation.environment p w)low).
 { unfold low;apply in_flat_map;exists(p,w);split;[exact seen|right;left;reflexivity]. }
 cbn [fst snd];unfold verify;repeat rewrite Bool.andb_true_iff;repeat split.
 - apply Nat.leb_le;lia.
 - apply Nat.leb_le;lia.
 - apply(proj2(root _ (or_introl eq_refl))),lawful;assumption.
 - apply(proj2(one _ d1)),dom_true.
 - apply(proj2(two _ d2)),dom_true.
 - apply Bool.eqb_true_iff,Bool.eq_true_iff_eq.
   change(eval l (Observation.environment p w)(scoped(Query.matrix q))=true <-> Observation.eval(Query.matrix q)(Observation.environment p w)=true).
   rewrite Observation.exact_eval;etransitivity;[exact(two _ mat)|apply ordinary].
Defined.
Theorem all_return (root:sentence(label names 0)=negative(Query.matrix q))
 (live:0<length names) p w (hp:p<=upper)(hw:w<=bound) :
 Public.run q names ws p w (proj1_sig common)<>None.
Proof. apply Public.returns;auto;exact(member _ _ _ _ _ p w _ hp hw (proj2_sig common)). Qed.
End Cover.
Print Assumptions common.
Print Assumptions all_return.
