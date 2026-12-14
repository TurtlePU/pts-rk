From Stdlib Require Import Arith.PeanoNat List Bool Lia Arith.Wf_nat.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetALU NetPropagate NetGates NetVector
 NetNumerals PRAMProgram PRAMSourceTape PRAMGeneratorMachine RAMScalarKernel RAMScalarCosts.
Import ListNotations.

Definition odd s:=1+2*s.
Definition low n s:=negb (n<?odd s*odd s).
Lemma digit_root n s:s=Nat.sqrt (n/4)-> Nat.b2n (low n s)+2*s=Nat.sqrt n.
Proof.
 intros ->;pose proof (Nat.sqrt_spec (n/4));pose proof (Nat.sqrt_spec n).
 pose proof (Nat.div_mod n 4 ltac:(lia));pose proof (Nat.mod_upper_bound n 4 ltac:(lia)).
 unfold low,odd;destruct (Nat.ltb_spec n ((1+2*Nat.sqrt(n/4))*(1+2*Nat.sqrt(n/4))));cbn [negb Nat.b2n];nia.
Qed.
Lemma bit_numeric c s:number (c::numeral s)=Nat.b2n c+2*s.
Proof. cbn [number];rewrite numeral_value;lia. Qed.
Lemma digit_numeric c:digit (nat_word (Nat.b2n c))=c.
Proof. destruct c;reflexivity. Qed.
Lemma bit_size xs b:length xs<=b->number xs<2^b.
Proof. intro L;eapply Nat.lt_le_trans;[apply word_range|apply Nat.pow_le_mono_r;lia]. Qed.
Definition level_fee b:=2*fee (2*(b+1))+20*b+50.
Lemma release bs s stack b:length bs<=b->s=Nat.sqrt(number bs/4)->
 reaches (up(nat_word s)(stream bs::stack)) (up(nat_word(Nat.sqrt(number bs)))stack) (level_fee b).
Proof.
 intros L Root.
 assert (SF:s < 2^b).
 { pose proof (Nat.sqrt_spec (number bs/4));pose proof (Nat.div_mod (number bs) 4 ltac:(lia));pose proof (bit_size bs b L);nia. }
 pose proof(numeral_bits _ _ SF) as SL.
 assert (OF:odd s<2^(b+1)).
 { rewrite Nat.pow_add_r;cbn [Nat.pow];unfold odd;lia. }
 assert (OO:odd s*odd s<2^(2*(b+1))).
 { replace (2*(b+1)) with ((b+1)+(b+1)) by lia;rewrite Nat.pow_add_r;nia. }
 set (limit:=2*(b+1)).
 assert (A:reaches (up(nat_word s)(stream bs::stack))
   (compute (copy_candidate (stream bs) stack) (duplicate (nat_word s))) 1) by (apply once;reflexivity).
 pose proof(duplicated (copy_candidate (stream bs) stack) (numeral s)) as B.
 pose proof(duplicated (multiply_candidate (nat_word s) (stream bs) stack) (true::numeral s)) as C.
 pose proof(alu Times (compare_candidate (nat_word s) (stream bs) stack)
 (true::numeral s) (true::numeral s) limit ltac:(cbn [length];unfold limit;lia) ltac:(cbn [length];unfold limit;lia)) as D.
 rewrite bit_numeric in D;change (calculate Times (Nat.b2n true+2*s) (Nat.b2n true+2*s)) with (odd s*odd s) in D.
 pose proof(alu Smaller (choose_digit (nat_word s) stack) bs (numeral(odd s*odd s)) limit
   ltac:(unfold limit;lia) (numeral_bits _ _ OO)) as E.
 rewrite numeral_value in E.
 cbn [ready calculate] in E;rewrite digit_numeric in E.
 pose proof(trim (normalized stack) (low (number bs) s::numeral s)) as F.
 rewrite bit_numeric,(digit_root _ _ Root) in F.
 eapply widen;[|exact (join _ _ _ _ _ A (join _ _ _ _ _ B (join _ _ _ _ _ C (join _ _ _ _ _ D (join _ _ _ _ _ E F)))))];
 cbn [length];unfold level_fee,limit;lia.
Qed.
Lemma stream_tail xs:tail(stream xs)=stream(tl xs).
Proof. destruct xs;reflexivity. Qed.
Definition descent b:=level_fee b+8*b+20.
Lemma down_result bs: forall stack b,length bs<=b->
 reaches (down (stream bs)stack) (up(nat_word(Nat.sqrt(number bs)))stack) ((length bs+1)*descent b).
Proof.
 induction bs as [bs IH] using (well_founded_induction_type (well_founded_ltof _ (@length bool))).
 intros stack b Fit;destruct bs as [|x xs].
 - eapply widen;[|apply once;reflexivity];cbn [length];unfold descent;lia.
 - set (bs:=x::xs);set (sub:=tl(tl bs)).
   assert (Short:length sub<length bs) by (unfold sub,bs;destruct xs;cbn;lia).
   assert (A:reaches (down (stream bs)stack) (compute (split_root stack) (duplicate (stream bs))) 1) by (apply once;reflexivity).
   pose proof(duplicated (split_root stack) bs) as C;cbn [ready] in C;rewrite !stream_tail in C.
   specialize(IH sub Short (stream bs::stack) b ltac:(fold bs in Fit;lia)).
   pose proof(release bs (Nat.sqrt(number sub)) stack b Fit ltac:(unfold sub;rewrite quarter_value;reflexivity)) as R.
   eapply widen;[|exact (join _ _ _ _ _ A (join _ _ _ _ _ C (join _ _ _ _ _ IH R)))];
    fold bs;fold bs in Fit;unfold descent;nia.
Qed.
