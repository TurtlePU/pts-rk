From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates NetRateAlgebra NetChosenLayout
 NetFullRun NetVerifier NetSupervisor RAMIntegratedVerifier PRAMSerialRates PRAMSerialVerifier PRAMSerialBudget Serial.
Import ListNotations.

Definition outer_state s:=host(NetSupervisor.outer s).
Definition reaches a m c s out:=fun r v=>RAMIntegratedVerifier.path a m c(outer_state s)r v(outer_state(Halt(stream out))).
Definition answers a m c s:=answer(reaches a m c s).

Lemma word_prefix a m c w p q : NetWords.runs w p q -> forall t,q=Answer t ->
 RAMIntegratedVerifier.path a m c(outer_state(FromWords p))(S w)(S w)(outer_state(Balanced t)).
Proof.
 induction 1 as [p|p b q w E T IH];intros t Q.
 - subst;apply RAMIntegratedVerifier.one;change(moves a m c(host(outer(FromWords(Answer t))))1(route(outer(Balanced t))));
   apply routing;reflexivity.
 - eapply RAMIntegratedVerifier.advance with(w:=1);[apply word_row;exact E|exact(IH t Q)].
Qed.
Lemma bit_prefix a m c w p q : NetBits.run c w p q -> forall s,
 (exists t,q=Pack(Answer t)/\s=Balanced t)\/q=Rejected/\s=Halt Nil ->
 RAMIntegratedVerifier.path a m c(outer_state(FromBits p))(S w)(S w)(outer_state s).
Proof.
 induction 1 as [p|p b q w E T IH];intros s Q.
 - destruct Q as [[t [-> ->]]|[-> ->]];apply RAMIntegratedVerifier.one.
   + change(moves a m c(host(outer(FromBits(Pack(Answer t)))))1(route(outer(Balanced t))));apply routing;reflexivity.
   + change(moves a m c(host(outer(FromBits Rejected)))1(route(outer(Halt Nil))));apply routing;reflexivity.
 - eapply RAMIntegratedVerifier.advance with(w:=1);[apply bit_row;exact E|exact(IH s Q)].
Qed.

Definition balanced a mode c C d:=forall ws t,let n:=length ws in let h:=Nat.log2_up n in let z:=physical_size c n in
 regular h t->NetWords.words t=map stream ws++repeat Blank (2^h-n)->Forall(fun x:list bool=>length x<=NetBits.width c n)ws->
 answers a mode c(Balanced t)(verdict mode(map number ws))(C*scale z^d)(base mode z*(C*scale z^d)).

Definition serial a m c K d:=
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w<=NetBits.width c n)ws ->
  answers a m c(words_start ws)(verdict m(map number ws))(K*(n+1))(K*word_base m n*level n^d)) /\
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w=NetBits.width c n)ws ->
  answers a m c(bits_start c(concat ws))(verdict m(map number ws))(K*(length(concat ws)+1))(K*word_base m n*level n^d)) /\
 forall input,let B:=length input in
  answers a m c(bits_start c input)(encoded m c input)(K*(B+1))(K*word_base m B*level B^d).

Theorem serial_from_balanced a m c A d:2<=c -> balanced a m c A d -> exists K,serial a m c K(S d).
Proof.
 intros C Run;destruct(PRAMSerialBudget.budget m c A d C)as [K [Fit Reject]];exists K;split.
 - intros ws n W;destruct(serial_word_bank(map stream ws))as [s [t [T [R [E F]]]]];rewrite length_map in R,E,F.
   destruct(Run ws t R E W)as [out [r [v [Go [Bool [Ok [D V]]]]]]];fold n in D,V,F.
   assert(Width:n<=(2*c)*(n+1)*level n)by(unfold level;nia).
   destruct(Fit n n (S s) r v (Nat.le_refl n) Width ltac:(nia) D V)as [Delay Work].
   exists out,(S s+r),(S s+v);split;[eapply RAMIntegratedVerifier.link;[eapply word_prefix;[exact T|reflexivity]|exact Go]|tauto].
 - assert(Group:forall ws,let n:=length ws in Forall(fun w:list bool=>length w=NetBits.width c n)ws ->
     answers a m c(bits_start c(concat ws))(verdict m(map number ws))(K*(length(concat ws)+1))(K*word_base m n*level n^S d)).
   { intros ws n W;set(B:=length(concat ws));assert(W':Forall(fun b:list bool=>length b<=NetBits.width c(length ws))ws).
     { subst n;eapply Forall_impl;[|exact W];intros b E;now rewrite E. }
     destruct(serial_bit_bank c ws ltac:(lia) W)as [s[t[T[R[E F]]]]];destruct(Run ws t R E W')as [out[r[v[Go[Bool[Ok[D V]]]]]]].
     fold n B in D,V,F;assert(Eq:B=bits c n)by(apply(length_uniform _ ws W)).
     pose proof(prefix_cost_bounds c n ltac:(lia))as [NB _];rewrite <-Eq in NB.
     assert(Width:B<=(2*c)*(n+1)*level n)by(rewrite Eq;replace(2*c)with(c+c)by lia;apply priced_words).
     destruct(Fit n B (S s) r v NB Width ltac:(nia) D V)as [Delay Work];
     exists out,(S s+r),(S s+v);split;[eapply RAMIntegratedVerifier.link;[eapply bit_prefix;[exact T|left;eexists;auto]|exact Go]|tauto]. }
   split;[exact Group|];apply (all_bits m c K (S d)(fun input=>reaches a m c(bits_start c input))C Group).
   intros input No;destruct(serial_bit_reject c input ltac:(lia) No)as [r[T F]];destruct(Reject(length input)(S r)ltac:(lia))as [D V].
   exists [],(S r),(S r);split;[eapply bit_prefix;[exact T|right;auto]|cbn [number];tauto || intuition discriminate].
Qed.
