(** Specialize the answer proposition to success of this exact finite test.
    The existing exhaustive search turns the resulting existence proof into
    a range list in Type. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ladder Rule Ports Observer Rectangle Query Search.
From DirectConstructiveWindow Require Reading Cover Bounded Rules.
Import E ListNotations.
Lemma bit_equality R a b : (Reading.bit R a <-> Reading.bit R b) -> Bool.eqb a b=true \/ R.
Proof. destruct a,b;cbn [Reading.bit Bool.eqb];tauto. Qed.
Lemma sequence R {X} (f:X->bool) xs :
 (forall x,In x xs -> f x=true \/ R) -> forallb f xs=true \/ R.
Proof. induction xs as [|x xs ih];cbn;auto;intro h.
 destruct(h x (or_introl eq_refl))as [hit|done];auto;rewrite hit;apply ih;intros y used;apply h;auto.
Qed.
Definition rectangle names ws (fields:writable names ws) q upper bound :
 {L|Rectangle.test names ws q upper bound L=true}.
Proof.
 apply DirectWindow.Search.choose.
 set(R:=exists L,Rectangle.test names ws q upper bound L=true).
 change R. set(uv:=pairs upper bound).
 pose(mid:=map(fun pw:nat*nat=>(dom,extend(fst pw)zero_env))uv).
 pose(low:=flat_map(fun pw:nat*nat=>let v:=Observation.environment(fst pw)(snd pw)in
   [(dom,v);(scoped(Query.matrix q),v)])uv).
 apply(Cover.three R (Nat.max upper bound)[(ledger names ws,zero_env)]mid low).
 intros [r [s [L [rp [sp [root [one two]]]]]]].
 enough(test:Rectangle.test names ws q upper bound(r::s::L)=true \/ R) by
   (destruct test as [yes|done];[exists(r::s::L);exact yes|exact done]).
 apply sequence;intros [p w] seen;cbn [fst snd].
 destruct(proj1(within _ _ _ _)seen)as [hp hw].
 assert(d1:In(dom,extend p zero_env)mid) by (apply in_map_iff;exists(p,w);auto).
 assert(d2:In(dom,Observation.environment p w)low) by
  (apply in_flat_map;exists(p,w);split;[exact seen|left;reflexivity]).
 assert(mat:In(scoped(Query.matrix q),Observation.environment p w)low) by
  (apply in_flat_map;exists(p,w);split;[exact seen|right;left;reflexivity]).
 pose proof(proj1(root _ (or_introl eq_refl))(Rules.lawful R _ _ fields)) as paid.
 pose proof(proj1(one _ d1)(Bounded.domain R (extend p zero_env) 0))as first.
 pose proof(proj1(two _ d2)(Bounded.domain R (Observation.environment p w) 0)) as second.
 change(Reading.bit R (eval(r::s::L)zero_env(ledger names ws)))in paid.
 change(Reading.bit R (eval(s::L)(extend p zero_env)dom))in first.
 change(Reading.bit R (eval L (Observation.environment p w)dom))in second.
 apply Reading.bits in paid,first,second.
 destruct paid as [paid|done],first as [first|done1],second as [second|done2];try(right;assumption).
 pose proof(two _ mat)as obs;unfold Cover.matches in obs;cbn [fst snd]in obs.
 destruct(bit_equality R _ _ (iff_trans(iff_sym obs)(Bounded.measured R _ _)))as [matrix|done];auto.
 left;unfold verify,Observation.accepts;rewrite paid,first,second,matrix.
 assert(p<=r /\ w<=s)as [pr ws0]by lia;apply Nat.leb_le in pr,ws0;now rewrite pr,ws0.
Defined.
Print Assumptions rectangle.
