From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector RAMPortGraph RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** The capacity of a catalog is the first power of two greater than its
    marker position.  Starting from the low bit, carry the preceding bit
    forward.  Set that position on the return trip exactly when every bit
    still above the preceding bit was zero.  The initial preceding bit is
    one, which gives the one-token catalog its capacity of one. *)
Inductive label:Set:=End|Bit(b:bool)|Scan(previous:bool)|Back(previous b:bool)|Result(nonzero overflow:bool).
Definition pos k:=match k with Scan _|Back _ _=>false|_=>true end.
Definition aux k:=match k with End=>0|Result _ _=>2|_=>1 end.
Definition c {A:Set} s(xs:list(term label A)):=node s xs.
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):=match p,n with
 |End,Scan k=>Some(equation(c(Result false k)[c End[];c End[]])(v 0))
 |Bit b,Scan k=>Some(equation(v 0)(c(Scan b)[c(Back k b)[v 1]]))
 |Result nz high,Back k b=>let any:=b||nz in
 Some(equation(c(Result any high)[c(Bit b)[v 0];c(Bit(k&&negb any))[v 1]])(v 2))
 |_,_=>None end.
Theorem signature:rules_well_formed pos aux table 6.
Proof. intros p n g;destruct p,n;try discriminate;intros E;injection E as <-. all:
 split;[reflexivity|];split;[reflexivity|];split;[apply conservation;reflexivity|];split;[apply internal_ok;reflexivity|];split;[reflexivity|cbn;lia]. Qed.
Fixpoint word {A:Set} bs:term label A:=match bs with []=>c End[]|b::tl=>c(Bit b)[word tl]end.
Fixpoint any bs:=match bs with []=>false|b::tl=>b||any tl end.
Fixpoint high k(bs:list bool):=match bs with []=>k|b::tl=>high b tl end.
Fixpoint mask k bs:=match bs with []=>[]|b::tl=>(k&&negb(any(b::tl)))::mask b tl end.
Definition cap n:=2^Nat.log2_up(S n).
Lemma mask_length k bs:length(mask k bs)=length bs.
Proof. revert k;induction bs;intro k;cbn;auto. Qed.
Lemma any_false bs:any bs=false <->number bs=0.
Proof. induction bs as[|[|] tl IH];[cbn;intuition|cbn;split;[discriminate|lia]|change(any tl=false <-> 2*number tl=0);rewrite IH;lia]. Qed.
Lemma cap_zero:cap 0=1. Proof. reflexivity. Qed.
Lemma cap_odd n:cap(1+2*n)=2*cap n.
Proof. unfold cap;replace(S(1+2*n))with(2*(S n))by lia;rewrite Nat.log2_up_double by lia;cbn[Nat.pow];lia. Qed.
Lemma cap_even n:0<n->cap(2*n)=2*cap n.
Proof. intro Pos;unfold cap;replace(S(2*n))with(2*n+1)by lia;rewrite Nat.log2_up_succ_double by lia;
 rewrite(Nat.log2_up_eqn(S n))by lia;change(2^S(S(Nat.log2 n))=2*2^S(Nat.log2 n));reflexivity. Qed.
Lemma valued bs:forall k,number(mask k bs)+2^length bs*Nat.b2n(high k bs)=
 (if any bs then cap(number bs)else Nat.b2n k).
Proof. induction bs as[|b tl IH];intro k;[cbn;lia|].
 specialize(IH b);destruct b.
 - cbn[mask any number length high orb negb]in *;rewrite andb_false_r;change(Nat.b2n true)with 1 in *;rewrite cap_odd;
   destruct(any tl)eqn:Has;[cbn[Nat.pow Nat.b2n]in *;lia|apply any_false in Has;rewrite Has,cap_zero;cbn[Nat.pow Nat.b2n]in *;lia].
 - cbn[mask any number length high orb]in *;change(Nat.b2n false)with 0 in *;destruct(any tl)eqn:Has.
   + assert(0<number tl)by(destruct(number tl)eqn:Z;[apply any_false in Z;congruence|lia]).
     cbn[Nat.add negb];rewrite cap_even by lia;rewrite andb_false_r;cbn[Nat.pow Nat.b2n]in *;lia.
   + cbn[negb];rewrite andb_true_r;cbn[Nat.pow Nat.b2n]in *;lia.
Qed.
Lemma no_overflow bs:cap(number bs)<2^length bs->high true bs=false /\ number(mask true bs)=cap(number bs).
Proof. intro Fits;pose proof(valued bs true)as P;destruct(any bs)eqn:H;[|apply any_false in H;rewrite H,cap_zero in *];
 destruct(high true bs);cbn[Nat.b2n]in *;split;try reflexivity;lia. Qed.
Lemma scan {A:Set} bs:forall k(o:term label A),RadixBackendWire.path pos table(equation(word bs)(c(Scan k)[o]))(1+2*length bs)(1+2*length bs)
 (equation(c(Result(any bs)(high k bs))[word bs;word(mask k bs)])o).
Proof. induction bs as[|b tl IH];intros k o;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
 replace(1+2*length(b::tl))with(1+((1+2*length tl)+1))by(cbn;lia).
 eapply RadixBackendWire.link;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|].
 eapply RadixBackendWire.link;[apply IH|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]. Qed.
Theorem capacity {A:Set} f pin(o:term label A):pin<2^f->cap pin<2^f->
 RadixBackendWire.path pos table(equation(word(digits f pin))(c(Scan true)[o]))(1+2*f)(1+2*f)
 (equation(c(Result(any(digits f pin))false)[word(digits f pin);word(digits f(cap pin))])o).
Proof. intros Pin Limit;set(bs:=digits f pin);assert(L:length bs=f)by apply digits_length;assert(N:number bs=pin)by(apply digits_number;exact Pin).
 destruct(@no_overflow bs ltac:(now rewrite L,N))as[H E];rewrite N in E;assert(D:mask true bs=digits f(cap pin)).
 { apply RadixRAMTrie.digits_unique;[now rewrite mask_length,L,digits_length|now rewrite digits_number by assumption]. }
 pose proof(@scan A bs true o)as Run;now rewrite H,D,L in Run. Qed.
Print Assumptions capacity.
