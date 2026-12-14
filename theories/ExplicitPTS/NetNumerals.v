From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector PRAMScan.
Import ListNotations.
Lemma binary_injective xs :forall ys,length xs=length ys->number xs=number ys->xs=ys.
Proof. induction xs as [|[|] xs IH];intros [|[|] ys] L E;cbn [length number Nat.b2n] in *;try lia;try reflexivity;f_equal;apply IH;lia. Qed.
Lemma canonical_numeral xs:canonical xs=numeral(number xs).
Proof. apply binary_injective;[|rewrite canonical_value,numeral_value;reflexivity].
  unfold numeral;rewrite digits_length;apply Nat.le_antisymm.
  - apply canonical_width;rewrite canonical_value;assert(S(number xs)<=2^Nat.log2_up(S(number xs))) by (apply Nat.log2_up_le_pow2;lia);lia.
  - apply Nat.log2_up_le_pow2;[lia|];pose proof(word_range(canonical xs));rewrite canonical_value in H;lia.
Qed.
Lemma shifted_power j:false::numeral(2^j)=numeral(2^S j).
Proof. apply binary_injective.
  - unfold numeral;cbn [length];rewrite !digits_length,!Nat.log2_up_succ_pow2 by lia;reflexivity.
  - cbn [number Nat.b2n];rewrite !numeral_value,Nat.pow_succ_r';lia. Qed.
Definition clockword n := match n with 0=>[false]|_=>numeral n end.
Lemma clock_length n:length(clockword n)=scan_depth n.
Proof. destruct n;[reflexivity|unfold clockword,numeral,scan_depth;rewrite digits_length,Nat.log2_up_eqn by lia;reflexivity]. Qed.
Definition digit0 xs :=hd false xs.
Definition aligned_bits xs:=negb(digit0 xs || digit0(tl xs)).
Lemma aligned_value xs: aligned_bits xs=(number xs mod 4=?0).
Proof. destruct xs as [|b [|c xs]];[reflexivity|destruct b;reflexivity|].
  assert (M:number(b::c::xs) mod 4=Nat.b2n b+2*Nat.b2n c).
  { replace (number(b::c::xs)) with ((Nat.b2n b+2*Nat.b2n c)+number xs*4) by (cbn [number];lia).
    rewrite Nat.Div0.mod_add;apply Nat.mod_small;destruct b,c;cbn;lia. }
  rewrite M;destruct b,c;reflexivity. Qed.
Lemma quarter_value xs:number(tl(tl xs))=number xs/4.
Proof. rewrite !half_value,Nat.Div0.div_div;reflexivity. Qed.
