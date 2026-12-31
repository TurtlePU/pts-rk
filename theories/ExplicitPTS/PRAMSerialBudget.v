From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetBits NetBitVerdict NetFullRun
 NetFrontRates NetRateAlgebra PRAMSerialRates PRAMSerialVerifier Serial.
Import ListNotations.

(** One pair of coefficients covers the word prefix, the bit prefix and
    rejection during the bit-length discovery pass. *)
Theorem budget mode c A d : 2<=c -> exists K,
 (forall n B k r v, n<=B -> B<=(2*c)*(n+1)*level n ->
  k<=(102+c)*(B+1) ->
  r<=A*scale(physical_size c n)^d ->
  v<=base mode(physical_size c n)*(A*scale(physical_size c n)^d) ->
  k+r<=K*(B+1) /\ k+v<=K*word_base mode n*level n^S d) /\
 (forall B k, k<=(30+4*c)*(B+2)+1 ->
  k<=K*(B+1) /\ k<=K*word_base mode B*level B^S d).
Proof.
 intros C;destruct(transfer mode c A d)as [Q Bill].
 set(q:=102+10*c+Q);set(K:=q*(2*c+2)+2*q);exists K;split.
 - intros n B k r v NB Size Prefix R V;destruct(Bill n r v R V)as [Delay Work];split.
   + assert(Q*(n+1)<=Q*(B+1))by(apply Nat.mul_le_mono_l;lia).
     unfold K,q;nia.
   + eapply Nat.le_trans;[eapply (prepend_work mode n B k q d v (2*c));[exact Size|lia|unfold q;nia|unfold q;nia]|].
     apply Nat.mul_le_mono_r,Nat.mul_le_mono_r;unfold K;lia.
 - intros B k Bad;assert(P:k<=K*(B+1)).
   { assert((30+4*c)*(B+2)+1<=(61+8*c)*(B+1))by nia.
     assert(61+8*c<=K)by(unfold K,q;nia).
     eapply Nat.le_trans;[exact Bad|];eapply Nat.le_trans;[eassumption|apply Nat.mul_le_mono_r;assumption]. }
   split;[exact P|];eapply Nat.le_trans;[exact P|];rewrite <-Nat.mul_assoc;apply Nat.mul_le_mono_l.
   eapply Nat.le_trans;[apply base_min|];replace (word_base mode B)with(word_base mode B*1)at 1 by lia;
   apply Nat.mul_le_mono_l,level_min.
Qed.

Definition answer (P:list bool->nat->nat->Prop) (yes:Prop) rounds work :=
 exists out r v,P out r v /\ (number out=0 \/ number out=1) /\
 (number out=1<->yes) /\ r<=rounds /\ v<=work.

(** Unique framing makes the all-bitstrings specification independent of
    the word count guessed by the length-discovery pass. *)
Theorem all_bits mode c K d (P:list bool->list bool->nat->nat->Prop) : 2<=c ->
 (forall ws,Forall(fun w:list bool=>length w=width c(length ws))ws ->
  answer(P(concat ws))(verdict mode(map number ws))
   (K*(length(concat ws)+1))(K*word_base mode(length ws)*level(length ws)^d)) ->
 (forall input,(forall n,length input<>bits c n) ->
  answer(P input)False (K*(length input+1))(K*word_base mode(length input)*level(length input)^d)) ->
 forall input,let B:=length input in
  answer(P input)(encoded mode c input)(K*(B+1))(K*word_base mode B*level B^d).
Proof.
 intros C Group Reject input B;destruct(bracket c B ltac:(lia))as [n [L U]];
 destruct(Nat.eq_dec B(bits c n))as [Eq|Bad].
 - set(w:=width c n);set(ws:=chunks n w input);assert(Length:B=n*w)by exact Eq;
   destruct(chunk_spec n w input Length)as [Input [N W]];fold ws in Input,N,W.
   assert(W':Forall(fun b:list bool=>length b=width c(length ws))ws)by(now rewrite N).
   destruct(Group ws W')as [out[r[v[Go [Bool [Ok [D V]]]]]]];rewrite Input in Go,D;rewrite N in V;fold B in D;
   exists out,r,v;split;[exact Go|split;[exact Bool|split;[rewrite <-Input,same_encoding;assumption|split;[exact D|]]]].
   pose proof(prefix_cost_bounds c n ltac:(lia))as [NB _];rewrite <-Eq in NB.
   apply (Nat.le_trans _ _ _ V);apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l,base_mono,NB|apply Nat.pow_le_mono_l,log_mono,NB].
 - assert(No:forall j,length input<>bits c j).
   { intros j;destruct(Nat.le_gt_cases j n);[pose proof(monotone_bits c j n H)|pose proof(monotone_bits c(S n)j H)];fold B;lia. }
   destruct(Reject input No)as [out [r [v [Go [Bool [Ok [D V]]]]]]];exists out,r,v;split;[exact Go|split;[exact Bool|split;[|auto]]].
   split;[intro Yes;contradiction(proj1 Ok Yes)|intros [ws [E [W _]]];exfalso;apply(No(length ws));rewrite <-E;apply(length_uniform _ ws W)].
Qed.
