From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetControl NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixPorts.
From PTSrk.ExplicitPTS.research Require RadixRankBits.
Import ListNotations.
Set Implicit Arguments.

(** One digit of three static operands and three donor fields, least
    significant first. A selected positive piece satisfies lo <= pos. *)
Record fixed_bits:Set:=Fixed{position:bool;limit:bool;ceiling:bool}.
Record stored_bits:Set:=Stored{lo:bool;hi:bool;src:bool}.
Definition column:=(fixed_bits*stored_bits)%type.
Record flags:Set:=Flags{lower_borrow:bool;upper_borrow:bool;overflow:bool;clip_borrow:bool}.
Definition zero:=Flags false false false false.
Definition diff x y p:=xorb(xorb x y)p.
Definition subb x y b:=NetControl.borrow x y b.
Definition plusc:=RadixRankBits.carry.
Definition update (col:column)(f:flags):flags*bool:=
 let '(p,d):=col in let delta:=diff(position p)(lo d)(lower_borrow f) in
 let s:=diff(src d)delta(overflow f) in
 (Flags(subb(position p)(lo d)(lower_borrow f))
       (subb(hi d)(limit p)(upper_borrow f))
       (plusc(src d)delta(overflow f))
       (subb(ceiling p)s(clip_borrow f)),s).
Fixpoint advance cs f: flags*bytes:=match cs with []=>(f,[])|c::tl=>
 let '(g,b):=update c f in let '(last,rest):=advance tl g in(last,b::rest)end.
Definition stat (p:fixed_bits->bool)(cs:list column):=map(fun c=>p(fst c))cs.
Definition donor (p:stored_bits->bool)(cs:list column):=map(fun c=>p(snd c))cs.
Definition num_static p cs:=number(stat p cs).
Definition num_donor p cs:=number(donor p cs).
Fixpoint diffs {A}(f:A->bool)(g:A->bool) xs b :=
 match xs with []=>[]|x::tl=>diff(f x)(g x)b::diffs f g tl(subb(f x)(g x)b)end.
Fixpoint borrows {A}(f:A->bool)(g:A->bool)xs b:=
 match xs with []=>b|x::tl=>borrows f g tl(subb(f x)(g x)b)end.
Lemma sub_at x y b:Nat.b2n(diff x y b)+Nat.b2n y+Nat.b2n b=Nat.b2n x+2*Nat.b2n(subb x y b).
Proof. destruct x,y,b;reflexivity. Qed.
Lemma minus_word {A}(f g:A->bool) xs :forall b,
 number(diffs f g xs b)+number(map g xs)+Nat.b2n b=number(map f xs)+2^length xs*Nat.b2n(borrows f g xs b) /\
 length(diffs f g xs b)=length xs.
Proof.
 induction xs;intro b;[cbn;lia|]. cbn [diffs borrows length map number];rewrite Nat.pow_succ_r'.
 destruct(IHxs(subb(f a)(g a)b))as [I L];pose proof(sub_at(f a)(g a)b);split;[lia|now rewrite L].
Qed.
Definition leftbit(c:column):=position(fst c).
Definition lobit(c:column):=lo(snd c).
Definition endbit(c:column):=limit(fst c).
Definition hibit(c:column):=hi(snd c).
Definition costbit(c:column):=ceiling(fst c).
Definition srcbit(c:column):=src(snd c).
Fixpoint sumdiff cs f:bytes:=match cs with []=>[]|(p,d)::tl=>
 let v:=diff(position p)(lo d)(lower_borrow f)in
 diff(ceiling p)(diff(src d)v(overflow f))(clip_borrow f)::sumdiff tl(fst(update(p,d)f))end.
Theorem digits_correct cs :forall f,let '(last,s):=advance cs f in
 let ds:=diffs leftbit lobit cs (lower_borrow f)in
 lower_borrow last=borrows leftbit lobit cs(lower_borrow f) /\
 upper_borrow last=borrows hibit endbit cs(upper_borrow f) /\
 number s+2^length cs*Nat.b2n(overflow last)=num_donor src cs+number ds+Nat.b2n(overflow f) /\
 number(sumdiff cs f)+number s+Nat.b2n(clip_borrow f)=num_static ceiling cs+2^length cs*Nat.b2n(clip_borrow last) /\
 length s=length cs /\ length(sumdiff cs f)=length cs.
Proof.
 induction cs as [|[p d] cs IH];intro f.
 - cbn [advance borrows diffs sumdiff num_donor donor num_static stat map number length fst snd Nat.pow];repeat split;try lia.
 - set (g:=fst(update(p,d)f));specialize(IH g);cbn [advance]. fold g;change(update(p,d)f)with(g,diff(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f)).
   destruct(advance cs g)as [z s]eqn:Run;destruct IH as (L & H & A & C & S & K).
   cbn beta iota;rewrite Run.

   split;[exact L|];split;[exact H|].
   cbn [diffs leftbit lobit fst snd num_donor donor num_static stat map number sumdiff length]in A,C |- *;fold g in A,C |- *.
   rewrite Nat.pow_succ_r'.
   pose proof(RadixRankBits.adder(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f))as Add.
   pose proof(sub_at(ceiling p)(diff(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f))(clip_borrow f))as Clip.
   change (Nat.b2n(src d)+Nat.b2n(diff(position p)(lo d)(lower_borrow f))+Nat.b2n(overflow f)=
    Nat.b2n(diff(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f))+2*Nat.b2n(overflow g))in Add.
   change(Nat.b2n(diff(ceiling p)(diff(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f))(clip_borrow f))
    +Nat.b2n(diff(src d)(diff(position p)(lo d)(lower_borrow f))(overflow f))+Nat.b2n(clip_borrow f)
    =Nat.b2n(ceiling p)+2*Nat.b2n(clip_borrow g))in Clip.
   repeat split;try lia.
all:unfold leftbit,lobit,num_static,num_donor,stat,donor in *;cbn [fst snd] in *;unfold g in *;cbn [update fst lower_borrow] in *;nia.

Qed.
Definition usable ok (g:flags):=ok && negb(lower_borrow g) &&negb(upper_borrow g).
Definition clipped(g:flags):=overflow g ||clip_borrow g.
Definition address ok cs:=let '(g,outbs):=advance cs zero in
 if usable ok g then Some(if clipped g then num_static ceiling cs else number outbs)else None.
Lemma borrow_less a b r base (c:bool):a<base->b<base->r<base->
 r+b=a+base*Nat.b2n c ->c=(a<?b).
Proof. destruct c;cbn [Nat.b2n];intros;destruct(Nat.ltb_spec a b);try reflexivity;lia. Qed.
Lemma static_bound p cs:num_static p cs<2^length cs.
Proof. unfold num_static;pose proof(word_range(stat p cs))as H;unfold stat in H;rewrite length_map in H;exact H. Qed.
Lemma donor_bound p cs:num_donor p cs<2^length cs.
Proof. unfold num_donor;pose proof(word_range(donor p cs))as H;unfold donor in H;rewrite length_map in H;exact H. Qed.
Theorem address_value ok cs:
 address ok cs=
 if ok && (num_donor lo cs<=?num_static position cs) && (num_static limit cs<=?num_donor hi cs)
 then Some(Nat.min (num_donor src cs+(num_static position cs-num_donor lo cs))(num_static ceiling cs))else None.
Proof.
 pose proof(digits_correct cs zero)as M;unfold address;destruct(advance cs zero)as [g s].
 destruct M as (L & H & A & C & S & K).
 pose proof(@minus_word _ leftbit lobit cs false)as [Low LL];pose proof(@minus_word _ hibit endbit cs false)as [High HL].
 change (number(diffs leftbit lobit cs false)+num_donor lo cs+0=num_static position cs+2^length cs*Nat.b2n(borrows leftbit lobit cs false))in Low.
 change (number(diffs hibit endbit cs false)+num_static limit cs+0=num_donor hi cs+2^length cs*Nat.b2n(borrows hibit endbit cs false))in High.
 cbn [zero lower_borrow upper_borrow overflow clip_borrow Nat.b2n]in A,C,L,H.
 rewrite <-L in Low;rewrite <-H in High;rewrite !Nat.add_0_r in Low,High,A,C.
 pose proof(word_range(diffs leftbit lobit cs false))as DL;rewrite LL in DL.
 pose proof(word_range(diffs hibit endbit cs false))as DH;rewrite HL in DH.
 pose proof(word_range s)as DS;rewrite S in DS;pose proof(word_range(sumdiff cs zero))as DC;rewrite K in DC.
 pose proof(@borrow_less _ _ _ _ _ (static_bound position cs)(donor_bound lo cs) DL Low)as LB.
 pose proof(@borrow_less _ _ _ _ _ (donor_bound hi cs)(static_bound limit cs) DH High)as HB.
 pose proof(@borrow_less _ _ _ _ _ (static_bound ceiling cs) DS DC C)as CB.
 unfold usable,clipped;rewrite LB,HB,CB,!Nat.ltb_antisym,!Bool.negb_involutive.
 destruct ok;[|reflexivity];cbn [andb].
 destruct (Nat.leb_spec(num_donor lo cs)(num_static position cs)), (Nat.leb_spec(num_static limit cs)(num_donor hi cs));try reflexivity.
 assert (B:lower_borrow g=false)by(rewrite LB;apply Nat.ltb_ge;lia);rewrite B in Low;cbn[Nat.b2n]in Low.
 destruct(overflow g);cbn[Nat.b2n orb]in A|-*.
 - rewrite Nat.min_r;[reflexivity|pose proof(static_bound ceiling cs);lia].
 - destruct(Nat.ltb_spec(num_static ceiling cs)(number s));cbn [orb];[rewrite Nat.min_r by lia|rewrite Nat.min_l by lia];cbn [andb orb];f_equal;destruct(Nat.leb_spec(number s)(num_static ceiling cs));cbn [negb];lia.
Qed.
Definition interleave cs:=flat_map(fun c:column=>[lo(snd c);hi(snd c);src(snd c)])cs.
Definition output_bits ok (g:flags) fallback_tag (top:bytes)(selectors:list(bool*bool))(revsum:bytes):bytes:=
 let use:=usable ok g in let cap:=clipped g in
 (if use then false else fallback_tag)::
 rev (map (fun p:((bool*bool)*bool)=>if use then(if cap then fst(fst p)else snd p)else snd(fst p))
       (combine selectors revsum)) ++
 rev(map(fun b=>if use then false else b)top).
Lemma advance_width cs f:length(snd(advance cs f))=length cs.
Proof. pose proof(digits_correct cs f)as S;destruct(advance cs f);apply S. Qed.
Print Assumptions address_value.
