From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** Opening a leaf transfers its payload to the caller. The zipper holds
    one sibling per key digit. Closing it with a replacement moves that
    replacement into the store, including when it is a long list of pieces. *)
Inductive trie (X:Type):=Empty|Tip(x:X)|Fork(l r:trie X).
Arguments Empty {X}. Arguments Tip {X}. Arguments Fork {X}.
Inductive context(X:Type):=Top|Up(side:bool)(sibling:trie X)(up:context X).
Arguments Top {X}. Arguments Up {X}.
Fixpoint read {X} k(t:trie X):option X:=match k,t with [],Tip x=>Some x|b::bs,Fork l r=>read bs(if b:bool then r else l)|_,_=>None end.
Fixpoint open_ {X} k(t:trie X)(c:context X):option X*context X:=match k with
 |[]=>((match t with Tip x=>Some x|_=>None end),c)
 |b::ks=>let '(l,r):=match t with Fork l r=>(l,r)|_=>(Empty,Empty)end in
 if b:bool then open_ ks r(Up true l c)else open_ ks l(Up false r c)end.
Fixpoint close {X}(c:context X)t:trie X:=match c with Top=>t|Up side sib up=>close up(if side then Fork sib t else Fork t sib)end.
Fixpoint write {X} k(v:X)(t:trie X):trie X:=match k with []=>Tip v|b::ks=>
 let '(l,r):=match t with Fork l r=>(l,r)|_=>(Empty,Empty)end in if b:bool then Fork l(write ks v r)else Fork(write ks v l)r end.
Inductive fits {X}:nat->trie X->Prop:=empty n:fits n Empty|tip x:fits 0(Tip x)|fork n l r:fits n l->fits n r->fits(S n)(Fork l r).
Lemma shape_write {X} k t(v:X):fits(length k)t->fits(length k)(write k v t).
Proof. revert t;induction k as[|[|]ks IH];intros t H;[constructor| |];destruct t;inversion H;subst;cbn [write];constructor;auto using fits. Qed.
Lemma read_empty {X} k:@read X k Empty=None. Proof. destruct k;reflexivity. Qed.
Lemma get {X} k:forall(t:trie X)c,fits(length k)t->fst(open_ k t c)=read k t.
Proof. induction k as[|b k IH];intros t c F;destruct t;try reflexivity;inversion F;subst;destruct b;cbn [open_ read];rewrite IH by auto using fits;now rewrite ?read_empty. Qed.
Lemma put {X} k:forall(t:trie X)c v,close(snd(open_ k t c))(Tip v)=close c(write k v t).
Proof. induction k as[|b k IH];intros t c v;[reflexivity|];destruct t,b;cbn [open_ write];rewrite IH;reflexivity. Qed.
Lemma read_write {X} k(v:X):forall t j,fits(length k)t->length j=length k->
 read j(write k v t)=if list_eq_dec Bool.bool_dec k j then Some v else read j t.
Proof. induction k as[|b k IH];intros t [|c j] Fit Len;try discriminate;[reflexivity|].
 assert(L:length j=length k)by(cbn[length]in Len;lia).
 destruct t;inversion Fit;subst;destruct b,c;cbn[write read];try rewrite IH by auto using fits;
 destruct(list_eq_dec Bool.bool_dec k j)as[<-|N];
 repeat match goal with |-context[list_eq_dec _ ?u ?v]=>destruct(list_eq_dec Bool.bool_dec u v);try congruence end;now rewrite ?read_empty. Qed.
Inductive label:Set:=End|Bit(b:bool)|Nil|Leaf|Branch|Root|Frame(side:bool)|Found(hit:bool)|Returned|Seek|Vacant|AtLeaf|Key|Put.
Definition pos k:=match k with Seek|Vacant|AtLeaf|Key|Put=>false|_=>true end.
Definition aux k:=match k with End|Nil|Root=>0|Bit _|Leaf|Found false|Returned=>1|Branch|Frame _|Found true|Vacant|Put=>2
 |Seek|AtLeaf=>3|Key=>4 end.
Definition go {A:Set}(t k ctx o:term label A):=equation t(node Seek[k;ctx;o]).
Definition fill {A:Set}(ctx t o:term label A):=equation ctx(node Put[t;o]).
Definition v:=@var label nat.
Definition table(p n:label):option(graph label nat):=match p,n with
 |Nil,Seek=>Some(equation(v 0)(node Vacant[v 1;v 2]))
 |Leaf,Seek=>Some(equation(v 1)(node AtLeaf[v 0;v 2;v 3]))
 |Branch,Seek=>Some(equation(v 2)(node Key[v 0;v 1;v 3;v 4]))
 |Bit b,Vacant=>Some(go(node Nil[])(v 0)(node(Frame b)[node Nil[];v 1])(v 2))
 |End,Vacant=>Some(equation(node(Found false)[v 0])(v 1))
 |End,AtLeaf=>Some(equation(node(Found true)[v 0;v 1])(v 2))
 |Bit true,Key=>Some(go(v 2)(v 0)(node(Frame true)[v 1;v 3])(v 4))
 |Bit false,Key=>Some(go(v 1)(v 0)(node(Frame false)[v 2;v 3])(v 4))
 |Root,Put=>Some(equation(node Returned[v 0])(v 1))
 |Frame true,Put=>Some(fill(v 1)(node Branch[v 0;v 2])(v 3))
 |Frame false,Put=>Some(fill(v 1)(node Branch[v 2;v 0])(v 3))
 |_,_=>None end.
Definition checked p n:=match table p n with None=>true|Some g=>
 pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?5)end.
Lemma all_rows p n:checked p n=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 5.
Proof. intros p n g E;pose proof(all_rows p n)as H;unfold checked in H;rewrite E,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L N] V] D] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Fixpoint word {A:Set}(bs:list bool):term label A:=match bs with []=>node End[]|b::bs=>node(Bit b)[word bs]end.
Section Payload.
Context {X A:Set}(datum:X->term label A).
Fixpoint store(t:trie X):term label A:=match t with Empty=>node Nil[]|Tip x=>node Leaf[datum x]|Fork l r=>node Branch[store l;store r]end.
Fixpoint stack(c:context X):term label A:=match c with Top=>node Root[]|Up b sib c=>node(Frame b)[store sib;stack c]end.
Definition found(p:option X*context X)(o:term label A):=let '(v,c):=p in match v with Some x=>equation(node(Found true)[datum x;stack c])o|None=>equation(node(Found false)[stack c])o end.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Theorem opening k:forall t c o,fits(length k)t->RadixBackendWire.path pos table(go(store t)(word k)(stack c)o)(2*length k+2)(2*length k+2)(found(open_ k t c)o).
Proof. induction k as[|b k IH];intros t c o F;destruct t;inversion F;subst.
 - eapply RadixBackendWire.step with(v:=1)(n:=1)(w:=1);[apply RadixBackendWire.firing;reflexivity|fire].
 - eapply RadixBackendWire.step with(v:=1)(n:=1)(w:=1);[apply RadixBackendWire.firing;reflexivity|fire].
 - replace(2*length(b::k)+2)with(1+(1+(2*length k+2)))by(cbn;lia);destruct b. all:step1;step1.
   + exact(IH Empty(Up true Empty c)o(empty _)).
   + exact(IH Empty(Up false Empty c)o(empty _)).
 - replace(2*length(b::k)+2)with(1+(1+(2*length k+2)))by(cbn;lia);destruct b. all:step1;step1.
   + exact(IH t2(Up true t1 c)o ltac:(assumption)).
   + exact(IH t1(Up false t2 c)o ltac:(assumption)).
Qed.
Fixpoint depth(c:context X):nat:=match c with Top=>0|Up _ _ c=>S(depth c)end.
Lemma opened k:forall t c,depth(snd(open_ k t c))=length k+depth c.
Proof. induction k as[|b k IH];intros t c;[reflexivity|];destruct t,b;cbn[open_];rewrite IH;cbn[depth length];lia. Qed.
Theorem closing c:forall t o,RadixBackendWire.path pos table(fill(stack c)(store t)o)(S(depth c))(S(depth c))(equation(node Returned[store(close c t)])o).
Proof. induction c as[|[|]s c IH];intros t o;[fire| |];eapply RadixBackendWire.step with(v:=1)(n:=S(depth c))(w:=S(depth c));[apply RadixBackendWire.firing;reflexivity|exact(IH (Fork s t)o)|apply RadixBackendWire.firing;reflexivity|exact(IH (Fork t s)o)]. Qed.
End Payload.
Print Assumptions opening.
Print Assumptions closing.
Print Assumptions read_write.
Print Assumptions signature.
