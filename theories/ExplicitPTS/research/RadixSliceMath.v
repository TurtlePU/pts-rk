From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetControl NetVector RAMPortGraph NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMArithmetic RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module A:=RadixRAMArithmetic.
Module W:=RadixBackendWire.
Inductive kind:Set:=Prefix|Inside|Owner.
Definition classify(borrow same:bool):=if borrow then Prefix else if same then Owner else Inside.
Inductive cmd:Set:=Read(b c eq:bool)|Y(b c eq x:bool)|Offset(b c eq x y:bool)|Bound(b c eq x y a:bool)
 |Last1(b eq:bool)|Last2(b eq:bool)|Last3(b eq:bool)|Push(y a k lo hi:bool)|Result(m:kind).
Inductive label:Set:=End|Bit(b:bool)|LocalEnd|LocalBit(b:bool)|C(s:cmd).
Definition pos k:=match k with C(Result _)=>true|C _=>false|_=>true end.
Definition aux k:=match k with End|LocalEnd=>0|Bit _|LocalBit _=>1|C(Read _ _ _)|C(Y _ _ _ _)|C(Offset _ _ _ _ _)|C(Bound _ _ _ _ _ _)=>4
 |C(Last1 _ _)=>3|C(Last2 _ _)|C(Result Prefix)=>2|C(Result Owner)=>6|C(Result Inside)=>4|_=>1 end.
Definition c {U:Set} s(xs:list(term label U)):=node(C s)xs.
Definition v:=@var label nat.
Definition select_ {X:Type} m (y a k lo hi:X):list X:=match m with Prefix=>[a;k]|Inside=>[a;k;lo;hi]|Owner=>[a;y;lo;hi;lo;hi]end.
Definition input {U:Set} b c0 eq xs ys a bound(o:term label U):=equation xs(c(Read b c0 eq)[ys;a;bound;o]).
Definition back m y a k lo hi:=let abs b u:=node(Bit b)[u] in let rel b u:=node(LocalBit b)[u]in
 match m with Prefix=>equation(c(Result Prefix)[abs a(v 0);abs k(v 1)])(v 2)
 |Inside=>equation(c(Result Inside)[abs a(v 0);abs k(v 1);rel lo(v 2);rel hi(v 3)])(v 4)
 |Owner=>equation(c(Result Owner)[abs a(v 0);abs y(v 1);rel lo(v 2);rel hi(v 3);rel lo(v 4);rel hi(v 5)])(v 6)end.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Bit x,C(Read b c0 eq)=>Some(equation(v 1)(c(Y b c0 eq x)[v 0;v 2;v 3;v 4]))
 |Bit y,C(Y b c0 eq x)=>Some(equation(v 2)(c(Offset b c0 eq x y)[v 1;v 0;v 3;v 4]))
 |Bit a,C(Offset b c0 eq x y)=>Some(equation(v 3)(c(Bound b c0 eq x y a)[v 1;v 2;v 0;v 4]))
 |Bit k,C(Bound b c0 eq x y a)=>Some(input(NetControl.borrow x a b)(NetControl.borrow y a c0)(eq && Bool.eqb x k)
  (v 1)(v 2)(v 3)(v 0)(c(Push y a k(A.outbit x a b)(A.outbit y a c0))[v 4]))
 |End,C(Read b _ eq)=>Some(equation(v 0)(c(Last1 b eq)[v 1;v 2;v 3]))
 |End,C(Last1 b eq)=>Some(equation(v 0)(c(Last2 b eq)[v 1;v 2]))
 |End,C(Last2 b eq)=>Some(equation(v 0)(c(Last3 b eq)[v 1]))
 |End,C(Last3 b eq)=>let m:=classify b eq in Some(equation(c(Result m)(select_ m(node End[])(node End[])(node End[])(node LocalEnd[])(node LocalEnd[])))(v 0))
 |C(Result m),C(Push y a k lo hi)=>Some(back m y a k lo hi)
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?8)end.
Lemma local p n:checked p n=true.
Proof. destruct p,n;try reflexivity;destruct s;try reflexivity;try destruct s0;try reflexivity;
 repeat match goal with m:kind|-_=>destruct m end;try reflexivity;unfold checked;cbn[table];destruct b,eq;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 8.
Proof. intros p n rhs T;pose proof(local p n)as H;unfold checked in H;rewrite T,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L N] V] D] A0] Z];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {U:Set}(bs:list bool):term label U:=match bs with []=>node End[]|b::tl=>node(Bit b)[word tl]end.
Fixpoint relative {U:Set}(bs:list bool):term label U:=match bs with []=>node LocalEnd[]|b::tl=>node(LocalBit b)[relative tl]end.
Definition answer {U:Set} m ys a bound lo hi(o:term label U):=equation(c(Result m)(select_ m(word ys)(word a)(word bound)(relative lo)(relative hi)))o.
Fixpoint same xs ys eq:=match xs,ys with x::xs,y::ys=>same xs ys(eq && Bool.eqb x y)|_,_=>eq end.
Definition diff xs a b:=A.arithmetic A.Minus xs a b Eq.
Lemma low_order xs:forall ys b lo hi,A.digits(A.arithmetic A.Minus xs ys b lo)=A.digits(A.arithmetic A.Minus xs ys b hi) /\
 A.flags(A.arithmetic A.Minus xs ys b lo)=A.flags(A.arithmetic A.Minus xs ys b hi).
Proof. induction xs;intros[|y ys] b lo hi;try solve[split;reflexivity].
 cbn[A.arithmetic A.digits A.flags];destruct(IHxs ys(A.transfer A.Minus a y b)(A.order lo a y)(A.order hi a y))as[D F];rewrite D,F;auto. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Theorem scan {U:Set} xs:forall ys a k b carry eq(o:term label U),length xs=length ys->length xs=length a->length xs=length k->
 let m:=classify(A.flags(diff xs a b))(same xs k eq)in
 W.path pos table(input b carry eq(word xs)(word ys)(word a)(word k)o)(5*length xs+4)(5*length xs+4)
 (answer m ys a k(A.digits(diff xs a b))(A.digits(diff ys a carry))o).
Proof. induction xs as[|x xs IH];intros[|y ys][|v a][|z k] b carry eq o Ly La Lk;try discriminate;cbn zeta.
 - change(5*length(@nil bool)+4)with(1+(1+(1+1)));step1;step1;step1;destruct b,eq;fire.
 - injection Ly as Ly;injection La as La;injection Lk as Lk.
   set(b':=NetControl.borrow x v b);set(c':=NetControl.borrow y v carry);set(q:=eq&&Bool.eqb x z).
   set(m:=classify(A.flags(diff xs a b'))(same xs k q)).
   pose proof(IH ys a k b' c' q(c(Push y v z(A.outbit x v b)(A.outbit y v carry))[o])Ly La Lk)as P;fold m in P.
   unfold diff at 1 2 3;cbn[A.arithmetic A.digits A.flags same];change(A.transfer A.Minus x v b)with b';change(A.transfer A.Minus y v carry)with c'.
   destruct(@low_order xs a b' (A.order Eq x v)Eq)as[D F];destruct(@low_order ys a c' (A.order Eq y v)Eq)as[E _];rewrite D,E,F;fold q (diff xs a b') (diff ys a c') m.
   replace(5*length(x::xs)+4)with(1+(1+(1+(1+((5*length xs+4)+1)))))by(cbn[length];lia).
   step1;step1;step1;step1;eapply W.link;[exact P|];destruct m;fire.
Qed.
Lemma same_exact xs:forall ys b,length xs=length ys->same xs ys b=(if list_eq_dec Bool.bool_dec xs ys then b else false).
Proof. induction xs as[|x xs IH];intros[|y ys]b L;try discriminate;[reflexivity|].
 cbn[same];rewrite IH by now injection L.
 destruct(list_eq_dec Bool.bool_dec (x::xs)(y::ys))as[E|N].
 - injection E as -> ->;destruct(list_eq_dec Bool.bool_dec ys ys);[destruct y,b;reflexivity|contradiction].
 - destruct(list_eq_dec Bool.bool_dec xs ys)as[<-|D];[destruct x,y,b;try reflexivity;congruence|reflexivity]. Qed.
Lemma minus f p a:p<2^f->a<2^f->let z:=diff(digits f p)(digits f a)false in
 A.flags z=(p<?a) /\ (a<=p->A.digits z=digits f(p-a)).
Proof. intros P B z;pose proof(@A.arithmetic_exact A.Minus(digits f p)(digits f a)false Eq ltac:(now rewrite !digits_length))as[L[_ Num]].
 fold z in L,Num;unfold A.numerical in Num;rewrite !digits_length,!digits_number in Num by assumption;rewrite digits_length in L;
 change(length(A.digits z)=f)in L;change(number(A.digits z)+a+0=p+2^f*Nat.b2n(A.flags z))in Num;
 assert(V:number(A.digits z)<2^f)by(rewrite <-L;apply word_range).
 destruct(A.flags z);cbn[Nat.b2n]in Num;destruct(Nat.ltb_spec p a);split;try reflexivity;try lia.
 intro Low;apply RadixRAMTrie.digits_unique;[now rewrite L,digits_length|rewrite digits_number by lia;lia]. Qed.
Definition region p a k:=if p<?a then Prefix else if p=?k then Owner else Inside.
Theorem site {U:Set} f p e a k(o:term label U):p<=e->e<2^f->a<2^f->k<2^f->
 W.path pos table(input false false true(word(digits f p))(word(digits f e))(word(digits f a))(word(digits f k))o)
 (5*f+4)(5*f+4)(answer(region p a k)(digits f e)(digits f a)(digits f k)(digits f(p-a))(digits f(e-a))o).
Proof. intros PE E A0 K;assert(P:p<2^f)by lia;pose proof(@scan U(digits f p)(digits f e)(digits f a)(digits f k)false false true o
 ltac:(now rewrite !digits_length)ltac:(now rewrite !digits_length)ltac:(now rewrite !digits_length))as Run;cbn zeta in Run;
 rewrite digits_length,same_exact in Run by now rewrite !digits_length.
 destruct(@minus f p a P A0)as[F D],(@minus f e a E A0)as[_ De];rewrite F in Run.
 unfold region;destruct(Nat.ltb_spec p a);[exact Run|];rewrite D,De in Run by lia;destruct(Nat.eqb_spec p k)as[<-|Ne].
 - destruct(list_eq_dec Bool.bool_dec (digits f p)(digits f p));[exact Run|contradiction].
 - destruct(list_eq_dec Bool.bool_dec (digits f p)(digits f k))as[Eq|N];[|exact Run];apply(f_equal number)in Eq;rewrite !digits_number in Eq by assumption;contradiction.
Qed.
Print Assumptions site.
Print Assumptions signature.
