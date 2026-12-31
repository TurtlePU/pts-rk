From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetBitVerdict NetFrontRates NetRateAlgebra NetChosenLayout NetFullRun NetVerifier PRAMSerialRates PRAMControllerRate Serial.
Import ListNotations.
Definition balanced a mode c C d:=forall ws t,let n:=length ws in let h:=Nat.log2_up n in let z:=physical_size c n in
 regular h t->NetWords.words t=map stream ws++repeat Blank (2^h-n)->Forall(fun x:list bool=>length x<=width c n)ws->
 exists out r v,NetVerifier.path a mode c (Balanced t) r v (Halt(stream out)) /\
 (number out=0 \/ number out=1) /\ (number out=1<->verdict mode(map number ws)) /\ r<=C*scale z^d /\ v<=base mode z*(C*scale z^d).
Definition words_start ws:=FromWords(Meet Wrap(chain(map stream ws))[Nil]).
Definition bits_start c input:=FromBits(boundary_state c 0 input []).
Definition encoded mode c input:=exists ws, concat ws=input /\ Forall(fun b:list bool=>length b=width c(length ws)) ws /\ verdict mode(map number ws).
Lemma word_path a m c w p q: NetWords.runs w p q->forall t,q=Answer t->NetVerifier.path a m c(FromWords p)(S w)(S w)(Balanced t).
Proof. induction 1 as [p|p b q w E T IH];intros t Q;[subst;apply one;reflexivity|].
 eapply NetVerifier.advance with(w:=1);[|apply IH;exact Q];destruct p;[cbn [NetVerifier.step];rewrite E;reflexivity|discriminate]. Qed.
Lemma bit_path a m c w p q:NetBits.run c w p q->forall s,(exists t,q=Pack(Answer t)/\s=Balanced t)\/q=Rejected/\s=Halt Nil->
 NetVerifier.path a m c(FromBits p)(S w)(S w)s.
Proof. induction 1 as [p|p b q w E T IH];intros s Q.
 - destruct Q as [[t [-> ->]]|[-> ->]];apply one;reflexivity.
 - eapply NetVerifier.advance with(w:=1);[|apply IH;exact Q];destruct p as [| |[|]];try discriminate;cbn [NetVerifier.step];rewrite E;reflexivity. Qed.
Lemma malformed a m c input:0<c->(forall n,length input<>bits c n)->exists r,
 NetVerifier.path a m c(bits_start c input)r r(Halt Nil) /\ r<=(30+4*c)*(length input+2)+1.
Proof. intros C Bad;destruct(serial_bit_reject c input C Bad)as [r[T B]];exists(S r);split;[eapply bit_path;[exact T|right;auto]|lia]. Qed.
Lemma same_encoding m c ws:2<=c->Forall(fun x:list bool=>length x=width c(length ws))ws->
 (encoded m c(concat ws)<->verdict m(map number ws)).
Proof. intros C W;split;[intros [ys [E [Y Ok]]];rewrite (framing_unique _ _ _ C E Y W) in Ok;exact Ok|intro V;exists ws;tauto]. Qed.
Definition word_result a m c ws K d:=exists out r v,NetVerifier.path a m c(words_start ws)r v(Halt(stream out))/\
 (number out=0 \/ number out=1) /\ (number out=1<->verdict m(map number ws)) /\
 r<=K*(length ws+1) /\ v<=K*word_base m(length ws)*level(length ws)^d.
Definition grouped_result a m c ws K d:=exists out r v,NetVerifier.path a m c(bits_start c(concat ws))r v(Halt(stream out))/\
 (number out=0 \/ number out=1) /\ (number out=1<->verdict m(map number ws)) /\
 r<=K*(length(concat ws)+1) /\ v<=K*word_base m(length ws)*level(length ws)^d.
Definition bit_result a m c input K d:=exists out r v,NetVerifier.path a m c(bits_start c input)r v(Halt(stream out))/\
 (number out=0 \/ number out=1) /\ (number out=1<->encoded m c input) /\
 r<=K*(length input+1) /\ v<=K*word_base m(length input)*level(length input)^d.
Lemma prepend_work mode n B k q d v Bdraw:
 B<=Bdraw*(n+1)*level n->1<=Bdraw->k<=q*(B+1)->v<=q*word_base mode n*level n^d->
 k+v<=(q*(Bdraw+2)+q)*word_base mode n*level n^S d.
Proof. intros D P K V;pose proof(base_min mode n)as Min;pose proof(level_min n d)as Log.
 assert(H:B+1<=(Bdraw+2)*word_base mode n*level n^S d).
 { rewrite Nat.pow_succ_r';pose proof(level_min n 1)as L;cbn [Nat.pow] in L.
   eapply Nat.le_trans with(m:=(Bdraw+2)*word_base mode n*level n);[nia|nia]. }
 assert(U:q*word_base mode n*level n^d<=q*word_base mode n*level n^S d)by(apply Nat.mul_le_mono_l,Nat.pow_le_mono_r;unfold level;lia).
 eapply Nat.le_trans;[apply Nat.add_le_mono;[eapply Nat.le_trans;[exact K|apply Nat.mul_le_mono_l,H]|eapply Nat.le_trans;[exact V|exact U]]|nia]. Qed.
Theorem serial_from_balanced a m c A d:2<=c->balanced a m c A d->
 exists K,(forall ws,Forall(fun b:list bool=>length b<=width c(length ws))ws->word_result a m c ws K(S d)) /\
 (forall ws,Forall(fun b:list bool=>length b=width c(length ws))ws->grouped_result a m c ws K(S d)) /\
 (forall input,bit_result a m c input K(S d)).
Proof.
 intros C Run;destruct(transfer m c A d)as [Q Bill];set(q:=200+10*c+Q);set(pay:=q*(2*c+2)+2*q).
 exists pay.
 assert(Word:forall ws,Forall(fun b:list bool=>length b<=width c(length ws))ws->word_result a m c ws pay(S d)).
 { intros ws W;set(n:=length ws);destruct(serial_word_bank(map stream ws))as [s [t [T [R [E F]]]]];rewrite length_map in R,E,F.
   destruct(Run ws t R E W)as [out [r [v [Go [Bool [Ok [D V]]]]]]];fold n in D,V,F;
   destruct(Bill n r v D V)as [Delay Work];pose proof(base_min m n)as Min;pose proof(level_min n d)as Log.
   exists out,(S s+r),(S s+v);split;[eapply NetVerifier.link;[eapply word_path;[exact T|reflexivity]|exact Go]|split;[exact Bool|split;[exact Ok|]]].
   fold n;split;[unfold pay,q;nia|].
   assert(Up:level n^d<=level n^S d) by(apply Nat.pow_le_mono_r;unfold level;lia).
   assert(B:Q*word_base m n*level n^d<=Q*word_base m n*level n^S d)by(apply Nat.mul_le_mono_l,Up).
   assert(Rate:65*(n+1)<=65*word_base m n*level n^S d)by(pose proof(level_min n(S d));nia).
   unfold pay,q;nia. }
 assert(Groups:forall ws,Forall(fun b:list bool=>length b=width c(length ws))ws->grouped_result a m c ws pay(S d)).
 { intros ws W;set(n:=length ws);set(B:=length(concat ws));assert(W':Forall(fun b:list bool=>length b<=width c(length ws))ws).
   { eapply Forall_impl;[|exact W];cbn;intros;lia. }
   destruct(serial_bit_bank c ws ltac:(lia) W)as [s[t[T[R[E F]]]]];destruct(Run ws t R E W')as [out[r[v[Go[Bool[Ok[D V]]]]]]].
   fold n B in D,V,F;destruct(Bill n r v D V)as [Delay Work].
   assert(Eq:B=bits c n)by(apply(length_uniform _ ws W)).
   pose proof(prefix_cost_bounds c n ltac:(lia))as [NB _];rewrite <-Eq in NB.
   exists out,(S s+r),(S s+v);split;[eapply NetVerifier.link;[eapply bit_path;[exact T|left;eexists;auto]|exact Go]|split;[exact Bool|split;[exact Ok|]]].
   fold n B;split;[unfold pay,q;nia|].
   eapply Nat.le_trans;[eapply (prepend_work m n B (S s) q d v (2*c));[rewrite Eq;replace(2*c)with(c+c)by lia;apply priced_words|lia|unfold q;nia|unfold q;nia]|].
   unfold pay;nia. }
 split;[exact Word|split;[exact Groups|]].
 intros input;set(B:=length input);destruct(bracket c B ltac:(lia))as [n [L U]];destruct(Nat.eq_dec B(bits c n))as [Eq|Bad].
 - set(w:=width c n);set(ws:=chunks n w input);assert(Length:B=n*w)by exact Eq;destruct(chunk_spec n w input Length)as [Input [N W]];fold ws in Input,N,W.
   assert(W':Forall(fun b:list bool=>length b=width c(length ws))ws)by(now rewrite N).
   destruct(Groups ws W')as [out[r[v[Go [Bool [Ok [D V]]]]]]];rewrite Input in Go,D;rewrite N in V;fold B in D;
   exists out,r,v;split;[exact Go|split;[exact Bool|split;[rewrite <-Input,same_encoding;assumption|split;[exact D|]]]].
   pose proof(prefix_cost_bounds c n ltac:(lia))as [NB _];rewrite <-Eq in NB.
   apply (Nat.le_trans _ _ _ V);apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l,base_mono,NB|apply Nat.pow_le_mono_l,log_mono,NB].
 - assert(No:forall j,length input<>bits c j).
   { intros j;destruct(Nat.le_gt_cases j n);[pose proof(monotone_bits c j n H)|pose proof(monotone_bits c(S n)j H)];fold B;lia. }
   destruct(malformed a m c input ltac:(lia) No)as [r[Go Bound]];exists [],r,r;split;[exact Go|split;[now left|split]].
   + cbn [number];split;[discriminate|intros [ws [E [W _]]];exfalso;apply(No(length ws));rewrite <-E;apply(length_uniform _ ws W)].
   + fold B in Bound|-*;assert(BR:r<=pay*(B+1)).
     { assert((30+4*c)*(B+2)+1<=(61+8*c)*(B+1))by nia.
       assert(61+8*c<=pay)by(unfold pay,q;nia).
       eapply Nat.le_trans;[exact Bound|];eapply Nat.le_trans;[eassumption|apply Nat.mul_le_mono_r;assumption]. }
     split;[exact BR|];eapply Nat.le_trans;[exact BR|];rewrite <-Nat.mul_assoc;apply Nat.mul_le_mono_l.
     eapply Nat.le_trans;[apply base_min|];replace (word_base m B)with(word_base m B*1)at 1 by lia;
       apply Nat.mul_le_mono_l,level_min.
Qed.
