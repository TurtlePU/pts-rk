From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetUniform NetFraming NetFrameRate NetFrontRates Serial.
Import ListNotations.
Fixpoint chunks n w (bs:list bool):=match n with 0=>[]|S j=>firstn w bs::chunks j w(skipn w bs)end.
Lemma chunk_spec n w:forall bs,length bs=n*w ->concat(chunks n w bs)=bs /\length(chunks n w bs)=n /\
 Forall (fun x:list bool=>length x=w)(chunks n w bs).
Proof. induction n as [|n IH];intros bs Size.
 - destruct bs;[cbn;auto|discriminate].
 - change(length bs=w+n*w)in Size;assert(Rest:length(skipn w bs)=n*w)by(rewrite length_skipn;lia).
   destruct(IH _ Rest)as [R [N W]];cbn [chunks concat length];rewrite R,firstn_skipn,N;split;[reflexivity|split;[reflexivity|constructor;[rewrite length_firstn;lia|exact W]]]. Qed.
Lemma monotone_bits c n m:n<=m->bits c n<=bits c m.
Proof. intro N;unfold bits;apply Nat.mul_le_mono;[exact N|apply Nat.mul_le_mono_l,Nat.log2_up_le_mono;lia]. Qed.
Definition framed_bit_answer c k input val:=
 (exists ws,concat ws=input /\Forall(fun x:list bool=>length x=width c(length ws))ws /\val=frame_answer k ws)\/
 ((forall n,length input<>bits c n) /\val=0).
Theorem binary_input_rate c k:0<c->exists C d,forall input,exists bs r v,
 path k c(BitFront(boundary_state c 0 input []))r v(Halt(stream bs)) /\framed_bit_answer c k input(number bs) /\
 r<=C*(length input+1) /\v<=C*(length input+1)*level(length input)^d.
Proof. intro C;destruct(frame_rates c k)as [a [d Rate]];destruct(absorb_power d)as [b Abs].
 exists(200+10*c+2*a*b+2*a),d;intros input;set(B:=length input).
 destruct(bracket c B C)as [n [L U]];destruct(Nat.eq_dec B(bits c n))as [Eq|Bad].
 - set(w:=width c n);set(ws:=chunks n w input);assert(Length:B=n*w)by exact Eq;
   destruct(chunk_spec n w input Length)as [Input [N W]];fold ws in Input,N,W.
   assert(W':Forall(fun x:list bool=>length x=width c(length ws))ws)by(now rewrite N).
   destruct(bits_controller k c ws C W')as [bs [r [v [Go [V [D T]]]]]];rewrite Input in Go,D,T;rewrite N in D,T;fold B w in D,T.
   exists bs,r,v;split;[exact Go|split;[left;exists ws;auto|]].
   pose proof(prefix_cost_bounds c n C)as [Nb _];rewrite <-Eq in Nb.
   set(h:=Nat.log2_up n);pose proof(Rate n)as P;pose proof(Abs h)as A;pose proof(padded_capacity n)as K;fold h w in P,K,D,T.
   replace(h+1)with(level n)in A by(unfold h,level;lia).
   assert(S:checker_rounds h w k n<=a*b*(2*(n+1))).
   { eapply Nat.le_trans;[exact P|eapply Nat.le_trans;[apply Nat.mul_le_mono_l,A|]];rewrite Nat.mul_assoc;apply Nat.mul_le_mono_l,K. }
   assert(X:checker_rounds h w k n*2^h<=a*level B^d*(2*(B+1))).
   { apply Nat.mul_le_mono;[eapply Nat.le_trans;[exact P|apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;unfold level;pose proof(Nat.log2_up_le_mono _ _ Nb);lia]|lia]. }
   assert(Z:0<level B^d)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;unfold level;lia).
   fold B;clear -D T S X Nb Z;set(y:=level B^d)in *;set(u:=checker_rounds h w k n)in *;split;nia.
 - assert(No:forall j,length input<>bits c j).
   { intros j;destruct (Nat.le_gt_cases j n);[pose proof(monotone_bits c j n H)|pose proof(monotone_bits c (S n) j H)];fold B;lia. }
   destruct(reject_length k c input C No)as [r [Go Bnd]];exists [],r,r;split;[exact Go|split;[right;auto|]].
   assert(Z:0<level B^d)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;unfold level;lia);fold B in Bnd|-*;clear -Bnd Z;set(y:=level B^d)in *;split;nia.
Qed.
