From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts SparseViewNames RadixGatherReads
 RadixScatterNextSeams RadixScatterNextMultiPiece RadixScatterNextInputs.
From PTSrk.ExplicitPTS.research Require RadixRankBits RadixOperandScalar RadixScatterNextAtlasHost.
Import ListNotations.
Set Implicit Arguments.
Record column:Set:=Column {cut:bool; stride:bool; coordinate:bool; block:bool; identifier:bool}.
Record state:Set:=State {prior_block:bool;prior_step:bool;mid_carry:bool;end_carry:bool;group_carry:bool;first:bool}.
Definition initial:=State false false false false true true.
Inductive reg:Set:=Mask|Step|Id|Group|ParentLow|ParentHigh|Id0|Id1|Block0|Block1|Pos0|End0|Pos1|End1.
Definition regs:=[Mask;Step;Id;Group;ParentLow;ParentHigh;Id0;Id1;Block0;Block1;Pos0;End0;Pos1;End1].
Definition base window x:=coordinate x && negb(window && cut x).
Definition advance window s x:=State(block x)(stride x)
 (RadixRankBits.carry(base window x)(stride x)(mid_carry s))
 (RadixRankBits.carry(base window x)(prior_step s)(end_carry s))(identifier x && group_carry s)false.
Definition get window s x r:=match r with Mask=>cut x|Step=>stride x|Id=>identifier x
 |Group=>window && xorb(identifier x)(group_carry s)|ParentLow=>if window then identifier x else coordinate x
 |ParentHigh=>window && block x|Id0|Id1=>window && identifier x|Block0=>window && prior_block s
 |Block1=>window &&(first s || prior_block s)|Pos0=>base window x
 |End0|Pos1=>RadixRankBits.digit(base window x)(stride x)(mid_carry s)
 |End1=>RadixRankBits.digit(base window x)(prior_step s)(end_carry s)end.
Fixpoint output window s xs r:=match xs with []=>[]|x::xs=>get window s x r::output window(advance window s x)xs r end.
Definition want window s xs r:=let f:=length xs in let b:=number(map(base window)xs) in let w:=number(map stride xs) in
 let i:=number(map identifier xs)in let k:=number(map block xs)in match r with
 |Mask=>map cut xs|Step=>map stride xs|Id=>map identifier xs
 |Group=>if window then digits f(i+Nat.b2n(group_carry s))else repeat false f
 |ParentLow=>if window then map identifier xs else map coordinate xs|ParentHigh=>if window then map block xs else repeat false f
 |Id0|Id1=>if window then map identifier xs else repeat false f
 |Block0=>if window then digits f(2*k+Nat.b2n(prior_block s))else repeat false f
 |Block1=>if window then digits f(2*k+Nat.b2n(first s||prior_block s))else repeat false f
 |Pos0=>map(base window)xs|End0|Pos1=>digits f(b+w+Nat.b2n(mid_carry s))
 |End1=>digits f(b+2*w+Nat.b2n(prior_step s)+Nat.b2n(end_carry s))end.
Lemma add_word f x y c a b:digits(S f)((Nat.b2n x+2*a)+(Nat.b2n y+2*b)+Nat.b2n c)=
 RadixRankBits.digit x y c::digits f(a+b+Nat.b2n(RadixRankBits.carry x y c)).
Proof. rewrite <-RadixOperandScalar.digits_bit;unfold RadixOperandScalar.bitnum;f_equal;pose proof(RadixRankBits.adder x y c);lia. Qed.
Lemma add_double f x y z c a b:digits(S f)((Nat.b2n x+2*a)+2*(Nat.b2n y+2*b)+Nat.b2n z+Nat.b2n c)=
 RadixRankBits.digit x z c::digits f(a+2*b+Nat.b2n y+Nat.b2n(RadixRankBits.carry x z c)).
Proof. rewrite <-RadixOperandScalar.digits_bit;unfold RadixOperandScalar.bitnum;f_equal;pose proof(RadixRankBits.adder x z c);lia. Qed.
Lemma shift_word f x c a:digits(S f)(2*(Nat.b2n x+2*a)+Nat.b2n c)=c::digits f(2*a+Nat.b2n x).
Proof. rewrite <-RadixOperandScalar.digits_bit;unfold RadixOperandScalar.bitnum;f_equal;lia. Qed.
Lemma inc_word f i c a:digits(S f)(Nat.b2n i+2*a+Nat.b2n c)=xorb i c::digits f(a+Nat.b2n(i && c)).
Proof. rewrite <-RadixOperandScalar.digits_bit;unfold RadixOperandScalar.bitnum;f_equal;destruct i,c;cbn;lia. Qed.
Theorem rows window xs:forall s r,output window s xs r=want window s xs r.
Proof. induction xs as[|x xs IH];intros s r.
 - destruct r,window;reflexivity.
 - cbn [output];rewrite IH;unfold want,get,advance;destruct r,window;
   cbn [map number length repeat prior_block prior_step mid_carry end_carry group_carry first andb];
   rewrite ?add_word,?add_double,?shift_word,?inc_word;reflexivity.
Qed.
Fixpoint zipper (ms ws ps bs ids:bytes):list column:=match ms,ws,ps,bs,ids with m::ms,w::ws,p::ps,b::bs,i::ids=>
 Column m w p b i::zipper ms ws ps bs ids|_,_,_,_,_=>[]end.
Definition selected_base b ms ps:=map(fun a:bool*bool=>snd a && negb(b && fst a))(combine ms ps).
Lemma zip_fields ms:forall ws ps bs ids,length ws=length ms->length ps=length ms->length bs=length ms->length ids=length ms->
 let xs:=zipper ms ws ps bs ids in map cut xs=ms /\ map stride xs=ws /\ map coordinate xs=ps /\ map block xs=bs /\ map identifier xs=ids /\ length xs=length ms /\
 forall b,map(base b)xs=selected_base b ms ps.
Proof. induction ms as[|m ms IH];intros[|w ws][|p ps][|b bs][|i ids]W P B I;try discriminate;[cbn;auto 8|].
 cbn[length]in W,P,B,I;injection W as W;injection P as P;injection B as B;injection I as I;destruct(IH _ _ _ _ W P B I)as(M&S&C&K&D&L&G).
 cbn [zipper map length cut stride coordinate block identifier];rewrite M,S,C,K,D,L;repeat split;try reflexivity.
 intro tag;unfold selected_base in *;cbn [combine map fst snd];rewrite G;reflexivity. Qed.
Lemma same_side b m n:forall ps,length ps=n->selected_base b(repeat m n)ps=if b && m then repeat false n else ps.
Proof. induction n as[|n IH];intros[|p ps]L;try discriminate;[destruct(b && m);reflexivity|].
 cbn [length]in L;injection L as E;unfold selected_base in *;cbn [map repeat combine fst snd];rewrite (IH ps E);destruct b,m,p;reflexivity. Qed.
Lemma masked_base b k f ps:k<=f->length ps=f->selected_base b(RadixScatterNextSeams.mask k f)ps=if b then repeat false k++skipn k ps else ps.
Proof. intros K L;unfold RadixScatterNextSeams.mask;rewrite <-(firstn_skipn k ps)at 1;unfold selected_base;rewrite combine_app by(rewrite repeat_length,length_firstn,L;lia);rewrite map_app.
 change(selected_base b(repeat true k)(firstn k ps)++selected_base b(repeat false(f-k))(skipn k ps)=(if b then repeat false k++skipn k ps else ps)).
 rewrite !same_side by(rewrite ?length_firstn,?length_skipn,L;lia);destruct b;[reflexivity|apply firstn_skipn]. Qed.
Definition dataset f k p b id:=zipper(RadixScatterNextSeams.mask k f)(digits f(2^(k-1)))(digits f p)(digits f b)(digits f id).
Definition off window (f:nat) k p b:=if window:bool then b*2^k else p.
Definition expected window f k p b id r:=let w:=2^(k-1)in let lo:=off window f k p b in match r with
 |Mask=>RadixScatterNextSeams.mask k f|Step=>digits f w|Id=>digits f id|Group=>digits f(if window then S id else 0)
 |ParentLow=>digits f(if window then id else p)|ParentHigh=>digits f(if window then b else 0)
 |Id0|Id1=>digits f(if window then id else 0)|Block0=>digits f(if window then 2*b else 0)
 |Block1=>digits f(if window then S(2*b)else 0)|Pos0=>digits f lo|End0|Pos1=>digits f(lo+w)|End1=>digits f(lo+2*w)end.
Lemma coordinate_bits tag f k p b: k<=f->p<2^f->(tag=true->b=p/2^k)->
 selected_base tag(RadixScatterNextSeams.mask k f)(digits f p)=digits f(off tag f k p b).
Proof. intros K P B;rewrite masked_base by(rewrite ?digits_length;lia);destruct tag;[|reflexivity];unfold off.
 subst b || rewrite (B eq_refl);apply binary_injective.
 - rewrite length_app,repeat_length,length_skipn,!digits_length;lia.
 - rewrite number_app,RadixScatterNextSeamPorts.zero_value,repeat_length,number_drop,digits_number by assumption.
   pose proof(Nat.pow_nonzero 2 k ltac:(lia))as NZ;pose proof(Nat.div_mod p(2^k)NZ)as E;rewrite digits_number by nia;nia. Qed.
Theorem coordinates window f k p b id:0<k<=f->p<2^f->b<2^f->id<2^f->
 (window=true->b=p/2^k)->forall r,output window initial(dataset f k p b id)r=expected window f k p b id r.
Proof. intros [K F] P B I Eq r;set(ms:=RadixScatterNextSeams.mask k f);assert(L:length ms=f)by(apply RadixScatterNextSeamPorts.mask_width;assumption).
 pose proof(@zip_fields ms(digits f(2^(k-1)))(digits f p)(digits f b)(digits f id)
 ltac:(rewrite digits_length,L;reflexivity)ltac:(rewrite digits_length,L;reflexivity)ltac:(rewrite digits_length,L;reflexivity)ltac:(rewrite digits_length,L;reflexivity))as X.
 unfold dataset;fold ms;rewrite rows;unfold want;destruct X as[M[S[C[T[D[Len G]]]]]].
 rewrite M,S,C,T,D,Len,L,G;unfold ms;rewrite (@coordinate_bits window f k p b F P Eq).
 assert(O:off window f k p b<2^f)by(unfold off;destruct window;[rewrite(Eq eq_refl);pose proof(Nat.div_mod p(2^k)(Nat.pow_nonzero 2 k ltac:(lia)));nia|assumption]).
 assert(W:2^(k-1)<2^f)by(apply Nat.pow_lt_mono_r;lia).
 rewrite !digits_number by assumption;destruct r,window;unfold expected,off,initial;cbn [group_carry first prior_block mid_carry end_carry prior_step Nat.b2n orb];
 rewrite ?RadixScatterNextAtlasHost.zero_digits,?Nat.add_0_r,?Nat.add_1_r;reflexivity. Qed.
Print Assumptions coordinates.
