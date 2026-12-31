From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetUniform NetFraming NetFrameRate.
From PTSrk.ExplicitPTS Require Serial.
Import ListNotations.
Lemma unary_exp k:k+1<=2^k.
Proof. induction k;[cbn;lia|rewrite Nat.pow_succ_r';lia]. Qed.
Lemma absorb_power d:exists C,forall k,(k+1)^d<=C*2^k.
Proof. induction d as [|d [C IH]].
 - exists 1;intro k;cbn [Nat.pow];pose proof(unary_exp k);lia.
 - exists (2*2^d*C);intro k;set(j:=k/2);pose proof(Nat.div_mod k 2 ltac:(lia))as K;
   pose proof(Nat.mod_upper_bound k 2 ltac:(lia))as R;fold j in K;assert(J:k+1<=2*(j+1))by lia.
   assert(U:2^(j+j)<=2^k)by(apply Nat.pow_le_mono_r;lia).
   eapply Nat.le_trans;[apply Nat.pow_le_mono_l;exact J|];rewrite Nat.pow_succ_r',Nat.pow_mul_l.
   assert(Y:2*(j+1)<=2*2^j)by(pose proof(unary_exp j);lia).
   eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact Y|apply Nat.mul_le_mono_l,IH]|].
   replace(2*2^j*(2^d*(C*2^j)))with((2*2^d*C)*2^(j+j))by(rewrite Nat.pow_add_r;nia);
    apply Nat.mul_le_mono_l,U. Qed.
Lemma padded_capacity n:2^Nat.log2_up n<=2*(n+1).
Proof. destruct n as [|n];[cbn;lia|];destruct n as [|n];[cbn;lia|].
 destruct(Nat.log2_up_spec(S(S n)) ltac:(lia))as [L U];set(h:=Nat.log2_up(S(S n)))in *.
 assert(0<h)by(unfold h;apply Nat.log2_up_pos;lia). replace h with(S(Nat.pred h)) at 1 by lia;rewrite Nat.pow_succ_r';lia. Qed.
Lemma binary_width c n:width c n<=c*(Nat.log2_up n+2).
Proof. unfold width,exponent;apply Nat.mul_le_mono_l,Nat.log2_up_le_pow2;[lia|].
 pose proof(binary_capacity n);rewrite Nat.pow_add_r;cbn [Nat.pow];assert(0<2^Nat.log2_up n)by(pose proof(Nat.pow_nonzero 2 (Nat.log2_up n) ltac:(lia));lia);lia. Qed.
Definition level n:=1+Nat.log2_up n.
Theorem frame_rates c k:exists C d,forall n,checker_rounds(Nat.log2_up n)(width c n) k n<=C*level n^d.
Proof. destruct(polynomial_framing k)as [a [d Rate]];exists (a*(2*c+2)^d),d;intro n.
 eapply Nat.le_trans;[apply Rate,binary_capacity|];unfold level.
 replace(a*(2*c+2)^d*(1+Nat.log2_up n)^d)with(a*((2*c+2)*(1+Nat.log2_up n))^d)by(rewrite Nat.pow_mul_l;lia).
 apply Nat.mul_le_mono_l,Nat.pow_le_mono_l;pose proof(binary_width c n);nia. Qed.
Theorem balanced_rate c k:exists C d,forall ws t,let n:=length ws in let h:=Nat.log2_up n in
 regular h t->words t=map stream ws++repeat Blank (2^h-n)->Forall(fun xs:list bool=>length xs<=width c n)ws->
 exists bs r v,path k c(Balanced t)r v(Halt(stream bs))/\number bs=frame_answer k ws /\r<=C*level n^d /\v<=C*(n+1)*level n^d.
Proof. destruct(frame_rates c k)as [a [d Rate]];exists(2*a),d;intros ws t n h R E W.
 destruct(balanced_controller k c h(width c n)ws t R E W)as [bs [r [v [Go [V [D T]]]]]].
 exists bs,r,v;split;[exact Go|split;[exact V|]];pose proof(Rate n)as P;fold n h in D,T,P;pose proof(padded_capacity n)as K;fold h in K.
 split;[nia|eapply Nat.le_trans;[exact T|eapply Nat.le_trans;[apply Nat.mul_le_mono;[exact P|exact K]|nia]]]. Qed.
Theorem serial_word_rate c k:exists C d,forall ws,let n:=length ws in Forall(fun xs:list bool=>length xs<=width c n)ws->
 exists bs r v,path k c(WordFront(Meet Wrap(chain(map stream ws))[Nil]))r v(Halt(stream bs))/\number bs=frame_answer k ws /\
 r<=C*(n+1) /\v<=C*(n+1)*level n^d.
Proof. destruct(frame_rates c k)as [a [d Rate]];destruct(absorb_power d)as [b Abs].
 exists(70+2*a*b+2*a),d;intros ws n W.
 destruct(words_controller k c(width c n)ws W)as [bs [r [v [Go [V [D T]]]]]].
 exists bs,r,v;split;[exact Go|split;[exact V|]];fold n in D,T.
 set(h:=Nat.log2_up n);pose proof(Rate n)as P;pose proof(Abs h)as A;pose proof(padded_capacity n)as K;fold h in P,K,D,T.
 replace(h+1)with(level n)in A by(unfold level,h;lia).
 assert(RateN:checker_rounds h (width c n) k n<=a*b*(2*(n+1))).
 { eapply Nat.le_trans;[exact P|eapply Nat.le_trans;[apply Nat.mul_le_mono_l,A|]];rewrite Nat.mul_assoc;apply Nat.mul_le_mono_l,K. }
 assert(Work:checker_rounds h(width c n)k n*2^h<=a*level n^d*(2*(n+1)))by(apply Nat.mul_le_mono;assumption).
 assert(L:0<level n^d)by(apply Nat.neq_0_lt_0,Nat.pow_nonzero;unfold level;lia).
 split;nia. Qed.
