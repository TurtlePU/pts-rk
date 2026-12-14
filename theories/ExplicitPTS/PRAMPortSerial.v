From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetFrontRates NetRateAlgebra NetChosenLayout
 NetFullRun NetVerifier RAMIntegratedVerifier PRAMSerialRates PRAMSerialVerifier PRAMSerialBudget Serial
 PRAMPortData RAMPortGraph RAMPortTrace NetCircuitSymbols NetHostTemplates NetFrontPorts NetPortVerifier.
Import ListNotations.
Set Universe Polymorphism.

Definition rules a mode c:=NetPortVerifier.table (root a mode c Parameters)(root a mode c Source)c.
Definition input (t:NetWords.tree):term NetPortVerifier.symbol Datatypes.unit:=
 PRAMPortData.datum NetPortVerifier.data(fun _=>var tt)t.
Definition initial:term NetPortVerifier.symbol Datatypes.unit:=node(Host NetHostTemplates.start)[var tt].
Definition bank t:=equation(node(circuit NetCircuitSymbols.Value)[input t])initial.
Definition word_state (s:NetWords.net):=body data(fun _=>var tt)(word_frame Word(circuit NetCircuitSymbols.Value)s)initial.
Definition bit_state (s:NetBits.conf):=body data(fun _=>var tt)(bit_frame Word Bits(circuit NetCircuitSymbols.Value)Failure s)initial.
Definition serial_words ws:=word_state(Meet Wrap(chain(map stream ws))[Nil]).
Definition serial_bits c input:=bit_state(boundary_state c 0 input []).
Definition result out:=equation(input(stream out))(var tt).
Definition reaches a mode c s out:=fun r v=>RAMPortTrace.path NetPortVerifier.positive(rules a mode c)s r v(result out).
Definition answers a m c s:=answer(reaches a m c s).

Lemma word_prefix a m c w p q: NetWords.runs w p q->RAMPortTrace.path NetPortVerifier.positive(rules a m c)(word_state p)w w(word_state q).
Proof.
 apply(NetFrontPorts.serial_words data Word(circuit NetCircuitSymbols.Value)Failure NetPortVerifier.arity NetPortVerifier.positive(rules a m c)
  eq_refl eq_refl(fun _=>eq_refl)(fun _=>eq_refl)(fun _ _=>eq_refl)).
Qed.
Lemma bit_prefix a m c w p q: NetBits.run c w p q->RAMPortTrace.path NetPortVerifier.positive(rules a m c)(bit_state p)w w(bit_state q).
Proof.
 apply(NetFrontPorts.serial_bits data Word Bits(circuit NetCircuitSymbols.Value)Failure NetPortVerifier.arity NetPortVerifier.positive(rules a m c)
  eq_refl eq_refl(fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)c(fun _ _=>eq_refl)(fun _ _=>eq_refl)).
Qed.
Lemma reject a m c:RAMPortTrace.path NetPortVerifier.positive(rules a m c)(bit_state Rejected)1 1(result []).
Proof. apply RAMPortTrace.one,firing;reflexivity. Qed.

Definition balanced a mode c C d:=forall ws t,let n:=length ws in let h:=Nat.log2_up n in let z:=physical_size c n in
 regular h t->NetWords.words t=map stream ws++repeat Blank (2^h-n)->Forall(fun x:list bool=>length x<=NetBits.width c n)ws->
 answers a mode c(bank t)(verdict mode(map number ws))(C*scale z^d)(base mode z*(C*scale z^d)).

Definition serial a m c K d:=
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w<=NetBits.width c n)ws ->
  answers a m c(serial_words ws)(verdict m(map number ws))(K*(n+1))(K*word_base m n*level n^d)) /\
 (forall ws,let n:=length ws in Forall(fun w:list bool=>length w=NetBits.width c n)ws ->
  answers a m c(serial_bits c(concat ws))(verdict m(map number ws))(K*(length(concat ws)+1))(K*word_base m n*level n^d)) /\
 forall input,let B:=length input in
  answers a m c(serial_bits c input)(encoded m c input)(K*(B+1))(K*word_base m B*level B^d).

Theorem serial_from_balanced a m c A d:2<=c -> balanced a m c A d -> exists K,serial a m c K(S d).
Proof.
 intros C Run;destruct(PRAMSerialBudget.budget m c A d C)as [K [Fit Reject]];exists K;split.
 - intros ws n W;destruct(serial_word_bank(map stream ws))as [s [t [T [R [E F]]]]];rewrite length_map in R,E,F.
   destruct(Run ws t R E W)as [out [r [v [Go [Bool [Ok [D V]]]]]]];fold n in D,V,F.
   assert(Width:n<=(2*c)*(n+1)*level n)by(unfold level;nia).
   destruct(Fit n n s r v (Nat.le_refl n) Width ltac:(nia) D V)as [Delay Work].
   exists out,(s+r),(s+v);split;[eapply RAMPortTrace.link;[apply word_prefix;exact T|exact Go]|tauto].
 - assert(Group:forall ws,let n:=length ws in Forall(fun w:list bool=>length w=NetBits.width c n)ws ->
     answers a m c(serial_bits c(concat ws))(verdict m(map number ws))(K*(length(concat ws)+1))(K*word_base m n*level n^S d)).
   { intros ws n W;set(B:=length(concat ws));assert(W':Forall(fun b:list bool=>length b<=NetBits.width c(length ws))ws).
     { subst n;eapply Forall_impl;[|exact W];intros b E;now rewrite E. }
     destruct(serial_bit_bank c ws ltac:(lia) W)as [s[t[T[R[E F]]]]];destruct(Run ws t R E W')as [out[r[v[Go[Bool[Ok[D V]]]]]]].
     fold n B in D,V,F;assert(Eq:B=bits c n)by(apply(length_uniform _ ws W)).
     pose proof(prefix_cost_bounds c n ltac:(lia))as [NB _];rewrite <-Eq in NB.
     assert(Width:B<=(2*c)*(n+1)*level n)by(rewrite Eq;replace(2*c)with(c+c)by lia;apply priced_words).
     destruct(Fit n B s r v NB Width ltac:(nia) D V)as [Delay Work];
     exists out,(s+r),(s+v);split;[eapply RAMPortTrace.link;[apply bit_prefix;exact T|exact Go]|tauto]. }
   split;[exact Group|];apply (all_bits m c K (S d)(fun input=>reaches a m c(serial_bits c input))C Group).
   intros input No;destruct(serial_bit_reject c input ltac:(lia) No)as [r[T F]];destruct(Reject(length input)(S r)ltac:(lia))as [D V].
   exists [],(S r),(S r);split;[replace (S r) with (r+1) by lia;eapply RAMPortTrace.link;[apply bit_prefix;exact T|apply reject]|cbn [number];tauto || intuition discriminate].
Qed.
