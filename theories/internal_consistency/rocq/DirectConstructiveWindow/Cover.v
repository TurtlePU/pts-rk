From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From DirectWitness Require Observation.
From DirectWindow Require Import Window Ladder Search.
From DirectConstructiveWindow Require Import Reading.
Import E ListNotations.
Section Cover.
Variable R:Prop.
Definition matches L (q:query) := truth R (snd q)(fst q) <-> bit R (eval L (snd q)(fst q)).
Definition exact L qs := forall q, In q qs -> matches L q.
Definition enough a v r := forall L,exact L(children a v r)->matches(r::L)(a,v).

Lemma universal_choice a v :
 J R ((forall x,truth R (extend x v)a) \/ exists x,truth R(extend x v)a->R).
Proof.
 intros use. apply (decide_relative R (exists x,truth R(extend x v)a->R)).
 intros [bad|no];[apply use;auto|]. apply use;left;intro x;apply stable.
 intro fail;apply no;now exists x.
Qed.
Lemma all_bits f r : bit R(Observation.scan f r) <-> forall i,i<=r->bit R(f i).
Proof.
 induction r as [|r ih];cbn [Observation.scan].
 - split;[intros h i bound;replace i with 0 by lia;exact h|intros h;apply h;lia].
 - assert(conj_bits: forall a b,bit R(a&&b) <-> bit R a /\ bit R b)
   by (intros [] [];simpl;tauto).
   rewrite conj_bits,ih;split;[intros [last prev] i bound;destruct(Nat.eq_dec i(S r));subst;auto;first [apply last|apply prev];lia|
    intro all;split;intros;apply all;lia].
Qed.
Lemma some_bits f r : bit R(negb(Observation.scan(fun x=>negb(f x)) r)) <->
 J R (exists i,i<=r /\ bit R(f i)).
Proof.
 destruct(negb(Observation.scan(fun x=>negb(f x))r))eqn:s;cbn [bit].
 - apply Observation.scan_some in s as [i [hi yes]];split;[intros _ use;apply use;exists i;split;[exact hi|rewrite yes;exact I]|auto].
 - split;[intros ans _;exact ans|intros h;apply h;intros [i [hi row]]].
   destruct(f i)eqn:hit;[|exact row]. exfalso;assert(bad:negb(Observation.scan(fun x=>negb(f x))r)=true)
    by (apply Observation.scan_some;exists i;auto);congruence.
Qed.
Lemma threshold a : forall v,J R (exists lower,forall r,lower<=r->enough a v r).
Proof.
 induction a;intros v use.
 all:try solve[apply use;exists 0;intros;red;intros;unfold matches;reflexivity].
 all:try solve[
 apply(IHa1 v);intros [s left];apply(IHa2 v);intros [t right];apply use;exists(Nat.max s t);
 intros r fit L ok;pose proof(left r ltac:(lia)L(fun q h=>ok q(in_or_app _ _ _ (or_introl h))))as l;
 pose proof(right r ltac:(lia)L(fun q h=>ok q(in_or_app _ _ _ (or_intror h))))as u;
 unfold matches in *;cbn [fst snd truth eval] in *;unfold J;
 destruct(eval(r::L)v a1),(eval(r::L)v a2);cbn [bit negb orb andb] in *;tauto].
 - apply(universal_choice a v);intros [all|[x bad]];apply use.
   + exists 0;intros r fit L ok;unfold matches;cbn [truth eval fst snd hd tl].
     rewrite all_bits;split;[intros _ i hi;apply (ok _ (opened a v r i hi)),all|auto].
   + exists x;intros r fit L ok;unfold matches;cbn [truth eval fst snd hd tl];rewrite all_bits;split.
     * intros all i hi;apply (ok _ (opened a v r i hi)),all.
     * intros observed i;apply explode,bad;apply (ok _ (opened a v r x fit)),observed,fit.
 - apply(decide_relative R (exists x,truth R(extend x v)a));intros [[x witness]|no];apply use.
   + exists x;intros r fit L ok;unfold matches;cbn [truth eval fst snd hd tl];rewrite some_bits.
     split;intros _ cont;apply cont;exists x;auto;split;auto;apply (ok _ (opened a v r x fit)),witness.
   + exists 0;intros r fit L ok;unfold matches;cbn [truth eval fst snd hd tl];rewrite some_bits.
     split;intros h cont;apply h.
     * exact no.
     * intros [x [hi observed]];apply no;exists x;apply (ok _ (opened a v r x hi)),observed.
Qed.
Lemma thresholds qs : J R(exists lower,forall r,lower<=r->forall q,In q qs->enough(fst q)(snd q)r).
Proof.
 induction qs as [|[a v] qs ih];intro use.
 - apply use;exists 0;intros r h q [].
 - apply ih;intros [s tail];apply(threshold a v);intros [t head];apply use;exists(Nat.max s t).
   intros r fit q [<-|inside];[apply head|apply tail];auto;lia.
Qed.
Lemma atomic_depth a : depth a=0->forall v,matches [] (a,v).
Proof.
 induction a;intros zero v;cbn [depth] in zero;try discriminate;try solve[unfold matches;reflexivity].
 all:pose proof(IHa1 ltac:(lia) v)as h;pose proof(IHa2 ltac:(lia) v)as k;
 unfold matches in *;cbn [fst snd eval truth] in *;unfold J;
 destruct(eval [] v a1),(eval [] v a2);cbn [bit negb andb orb] in *;tauto.
Qed.
Lemma cover n : forall qs,(forall q,In q qs->depth(fst q)<=n)->J R(exists L,exact L qs).
Proof.
 induction n as [|n ih];intros qs bounds use.
 - apply use;exists [];intros [a v] mem;apply atomic_depth;specialize(bounds _ mem);cbn in bounds;lia.
 - apply(thresholds qs);intros [r top];apply(ih(descendants qs r)).
   + intros [b w] h;apply in_flat_map in h as [[a v] [old sub]];specialize(bounds _ old);cbn in *;
     pose proof(shorter a v r b w sub);lia.
   + intros [L ok];apply use;exists(r::L);intros [a v] h;apply(top r (le_n _) _ h L).
     intros q j;apply ok,in_flat_map;exists(a,v);auto.
Qed.
Lemma layer qs r L (step:forall q,In q qs->enough(fst q)(snd q)r)
 (below:exact L(descendants qs r)) : exact (r::L) qs.
Proof. intros q h;apply(step q h L);intros x j;apply below,in_flat_map;exists q;auto. Qed.
Theorem three floor (a b c:list query) : J R(exists r s L, floor<=r /\ floor<=s /\
 exact(r::s::L)a /\ exact(s::L)b /\ exact L c).
Proof.
 intro use;apply(thresholds a);intros [p step];pose(r:=Nat.max p floor).
 pose(mid:=b++descendants a r);apply(thresholds mid);intros [q next];pose(s:=Nat.max q floor).
 pose(last:=c++descendants mid s);apply(cover(height last)last(tall last));intros [L ok].
 assert(middle:exact(s::L)mid) by (apply layer;[apply next;unfold s;lia|intros x h;apply ok,in_or_app;auto]).
 apply use;exists r,s,L;repeat apply conj;try(unfold r,s;lia).
 - apply layer;[apply step;unfold r;lia|intros x h;apply middle,in_or_app;auto].
 - intros x h;apply middle,in_or_app;auto.
 - intros x h;apply ok,in_or_app;auto.
Qed.
End Cover.
Print Assumptions three.
