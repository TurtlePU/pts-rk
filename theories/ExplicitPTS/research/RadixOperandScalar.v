From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals ClosedTarget.
From PTSrk.ExplicitPTS.research Require Import RadixOperandEvents.
Import ListNotations.
Set Implicit Arguments.

Inductive transform:Set:=Copy|Plus|Minus|Zero|Literal.
Inductive header:Set:=Head(lo hi:bool)(use:transform).
Definition mode(k:form)(cmp:comparison):header:=match k with
 |Rank=>Head false false Copy|Global=>Head true false Plus|Index false=>Head false true Copy
 |Index true=>match cmp with Lt=>Head false true Copy|Eq=>Head true false Zero|Gt=>Head false true Minus end
 |Operator _=>Head true true Literal end.
Definition total(c:comparison)(p q:nat):=match p?=q with Eq=>c|r=>r end.
Definition order (c:comparison)(x y:bool):=if Bool.eqb x y then c else if x then Gt else Lt.
Lemma order_digits c x y p q:total c(Nat.b2n x+2*p)(Nat.b2n y+2*q)=total(order c x y)p q.
Proof. unfold order,total;destruct x,y;cbn [Nat.b2n Bool.eqb];repeat match goal with
 |-context[?p?=?q]=>destruct (Nat.compare_spec p q)end;auto;lia. Qed.
Definition choose_bit (t:transform)(x up down lit:bool):=match t with Copy=>x|Plus=>xorb x up|Minus=>xorb x down|Zero=>false|Literal=>lit end.
Definition delta(t:transform)(p:nat)(up down:bool)(lit:nat):=match t with Copy=>p|Plus=>p+Nat.b2n up|Minus=>p-Nat.b2n down|Zero=>0|Literal=>lit end.
Definition code(k:form):=match k with Operator lam_tag=>1|Operator app_tag=>2|_=>0 end.
Definition high(k:form):=match k with Operator app_tag=>true|_=>false end.
Definition low(k:form):=match k with Operator lam_tag=>true|_=>false end.
Definition bitnum (b:bool)(n:nat):=Nat.b2n b+2*n.
Lemma divbit b k:Nat.div2(bitnum b k)=k.
Proof. unfold bitnum;destruct b;cbn [Nat.b2n];change(Nat.div2(S(2*k))=k)||change(Nat.div2(2*k)=k);auto using Nat.div2_succ_double,Nat.div2_double. Qed.
Lemma oddbit b k:Nat.odd(bitnum b k)=b.
Proof. induction k;[destruct b;reflexivity|]. replace(bitnum b(S k))with(S(S(bitnum b k)))by(unfold bitnum;lia);rewrite Nat.odd_succ_succ;exact IHk. Qed.
Lemma delta_step t x up down lit p n:
 (t=Minus->down=true->0<bitnum x p)->
 delta t(bitnum x p)up down(bitnum lit n)=
 bitnum(choose_bit t x up down lit)(delta t p (up&&x)(down&&negb x)n).
Proof. destruct t,x,up,down,lit;cbn [delta bitnum Nat.b2n choose_bit xorb negb andb];intros;try reflexivity;
 unfold bitnum in *;simpl in *;try lia;try (specialize(H eq_refl eq_refl);lia). Qed.
Definition payload {A}(hi:header)(f:transform->A):=match hi with Head _ _ t=>f t end.
Definition wrapped(h:header)(bits:list bool):=match h with Head lo hi _=>lo::hi::bits end.
Definition scalar w(k:form)p q:=let h:=mode k(p?=q)in
 wrapped h(payload h(fun t=>digits w(delta t p true true(code k)))).
Lemma tag_word k p q: token_word(match k with Rank=>rank_token p|Global=>global_token(S p)|Index false=>index_token p|
 Index true=>match p?=q with Lt=>index_token p|Eq=>global_token 0|Gt=>index_token(pred p)end|Operator op=>binary_token op end)=
 match mode k(p?=q)with Head lo hi t=>bitnum lo(bitnum hi(delta t p true true(code k)))end.
Proof. destruct k as [| |[]|[]];try destruct(p?=q);cbn [token_word mode bitnum delta Nat.b2n code];unfold bitnum; simpl;lia. Qed.
Lemma digits_bit w b n:digits(S w)(bitnum b n)=b::digits w n.
Proof. cbn [digits];rewrite oddbit,divbit;reflexivity. Qed.
Theorem encoded w k v q:scalar w k(number v)q=digits(S(S w))(token_word(one q k v)).
Proof. unfold one;rewrite tag_word;unfold scalar;destruct(mode k(number v?=q));rewrite !digits_bit;reflexivity. Qed.
Print Assumptions encoded.
