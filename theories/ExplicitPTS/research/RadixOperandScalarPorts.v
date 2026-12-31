From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames RAMPortGraph RAMPortTrace RAMPortInjection RAMPortRuleIntegrity NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require Import RadixOperandEvents RadixOperandScalar.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module W:=RadixBackendWire.
Inductive state:Set:=State(k:form)(cmp:comparison)(up down lo hi:bool).
Definition advance(st:state)(x y:bool):=match st with State k cmp up down lo hi=>State k(order cmp x y)(up&&x)(down&&negb x)hi false end.
Definition finish st:=match st with State k cmp _ _ _ _=>mode k cmp end.
Inductive symbol:Set:=End|Bit(b:bool)|Read(st:state)|Take(st:state)(y:bool)|Done(st:state)
 |Frame(x y up down lit:bool)|Return(h:header).
Definition pos k:=match k with End|Bit _|Return _=>true|_=>false end.
Definition aux k:=match k with End=>0|Read _|Take _ _|Return _=>2|_=>1 end.
Definition v:=@var symbol nat.
Definition queued {A:Set} st x y (depth arg o:term symbol A):=match st with State _ _ u d l _=>
 equation depth(node(Read(advance st x y))[arg;node(Frame x y u d l)[o]])end.
Definition table(p n:symbol):option(graph symbol nat):= match p,n with
 |Bit y,Read st=>Some(equation(v 1)(node(Take st y)[v 0;v 2]))
 |End,Read st=>Some(equation(v 0)(node(Done st)[v 1]))
 |Bit x,Take st y=>Some(queued st x y(v 1)(v 0)(v 2))
 |End,Take st y=>Some(queued st false y(v 0)(node End[])(v 1))
 |End,Done st=>Some(equation(node(Return(finish st))[node End[];node End[]])(v 0))
 |Return(Head a b t),Frame x y u d l=>Some(equation(node(Return(Head a b t))[node(Bit y)[v 0];node(Bit(choose_bit t x u d l))[v 1]])(v 2))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?4)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p,n;try destruct st;try destruct st0;try destruct h;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 4.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H.
 destruct H as [[[[[P0 N] F] B] A] L];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set}(bits:list bool):term symbol A:=match bits with []=>node End[]|b::bs=>node(Bit b)[word bs]end.
Definition start {A:Set} s d p(o:term symbol A):=equation(word d)(node(Read s)[word p;o]).
Definition returned {A:Set} h d p(o:term symbol A):=equation(node(Return h)[word d;word p])o.
Definition here(p:list bool):=hd false p.
Lemma number_split p:number p=bitnum(here p)(number(tl p)).
Proof. destruct p;reflexivity. Qed.
Lemma amount lo hi:bitnum lo(Nat.b2n hi)=bitnum lo(bitnum hi(Nat.b2n false)).
Proof. unfold bitnum;cbn [Nat.b2n];lia. Qed.
Definition cycles (d:list bool):=3*length d+2.
Lemma run {A:Set} d:forall p k cmp up down lo hi a b t(o:term symbol A),
 length p<=length d->mode k(total cmp(number p)(number d))=Head a b t->
 (t=Minus->down=true->0<number p)->
 W.path pos table(start(State k cmp up down lo hi)d p o)(cycles d)(cycles d)
 (returned(Head a b t)d(digits(length d)(delta t(number p)up down(bitnum lo(Nat.b2n hi))))o).
Proof.
 induction d as [|y ys IH];intros p k cmp up down lo hi a b t o L HeadEq Positive.
 - destruct p;[|cbn in L;lia]. cbn [number total Nat.compare]in HeadEq. change(cycles [])with(1+1).
   eapply W.step with(v:=1);[apply W.firing;reflexivity|]. rewrite <-HeadEq;apply W.one,W.firing;reflexivity.
 - set(x:=here p);set(xs:=tl p).
   assert(P:number p=bitnum x(number xs))by apply number_split.
   change (mode k(total cmp(number p)(bitnum y(number ys)))=Head a b t)in HeadEq.
   rewrite P in HeadEq;unfold bitnum in HeadEq;rewrite order_digits in HeadEq.
   assert(Small:length xs<=length ys)by(destruct p;cbn [xs tl length]in *;lia).
   assert(Pos:t=Minus->down&&negb x=true->0<number xs).
   { intros M Z;apply andb_true_iff in Z as [Z N];apply negb_true_iff in N;specialize(Positive M Z);rewrite P,N in Positive;unfold bitnum in Positive;cbn [Nat.b2n]in Positive;lia. }
   set(cont:=node(Frame x y up down lo)[o]).
   pose proof(IH xs k(order cmp x y)(up&&x)(down&&negb x)hi false a b t cont Small HeadEq Pos)as R.
   replace(cycles(y::ys))with(1+(1+(cycles ys+1)))by(unfold cycles;cbn [length];lia).
   eapply W.step;[apply W.firing;reflexivity|].
   eapply W.step with(u:=start(State k(order cmp x y)(up&&x)(down&&negb x)hi false)ys xs cont);[destruct p;apply W.firing;reflexivity|].
   eapply W.link;[exact R|].
   cbn [length];rewrite P,amount,delta_step by (intros;rewrite <-P;auto);rewrite digits_bit.
   destruct hi;apply W.one,W.firing;reflexivity.
Qed.
Definition initial k:=State k Eq true true(low k)(high k).
Lemma initialized p q:total Eq p q=(p?=q). Proof. unfold total;destruct(p?=q);reflexivity. Qed.
Lemma code_bits k:bitnum(low k)(Nat.b2n(high k))=code k. Proof. destruct k;try destruct op;reflexivity. Qed.
Theorem compile {A:Set} k d p(o:term symbol A):length p<=length d->
 let h:=mode k(number p?=number d)in
 W.path pos table(start(initial k)d p o)(cycles d)(cycles d)
 (returned h d(payload h(fun t=>digits(length d)(delta t(number p)true true(code k))))o).
Proof.
 intro L;cbn zeta;destruct(mode k(number p?=number d))as [a b t]eqn:H;cbn [payload];rewrite <-code_bits;apply run;
 [exact L|now rewrite initialized|].
 intros -> _;destruct k as [| |[]|op];try discriminate;destruct(Nat.compare_spec(number p)(number d));inversion H;lia.
Qed.
Print Assumptions compile.
