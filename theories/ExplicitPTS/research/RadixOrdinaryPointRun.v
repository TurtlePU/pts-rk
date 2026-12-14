From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryPoint.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryReduce RadixRAMContract RadixRAMCursor RadixRAMBuild RadixRAMArithmetic RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition ct s:=K(RadixOrdinaryReduce.native s).
Lemma ctrules p n:table(ct p)(ct n)=option_map(place ct)(RadixRAMContract.table p n).
Proof. unfold ct;rewrite older,RadixOrdinaryReduce.contract;destruct(RadixRAMContract.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma arrules p n:table(ar p)(ar n)=option_map(place ar)(RadixRAMArithmetic.table p n).
Proof. change(table(ct(RadixRAMContract.cur(RadixRAMCursor.Old p)))(ct(RadixRAMContract.cur(RadixRAMCursor.Old n)))=option_map(place ar)(RadixRAMArithmetic.table p n));rewrite ctrules,RadixRAMContract.cur_rules,RadixRAMCursor.inherited;destruct(RadixRAMArithmetic.table p n);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Lemma trrules p n:table(tr p)(tr n)=option_map(place tr)(RadixRAMTrie.table p n).
Proof. change(table(ct(RadixRAMContract.src(RadixRAMBuild.Old p)))(ct(RadixRAMContract.src(RadixRAMBuild.Old n)))=option_map(place tr)(RadixRAMTrie.table p n));rewrite ctrules,RadixRAMContract.src_rules,RadixRAMBuild.inherited;destruct(RadixRAMTrie.table p n);[cbn[option_map];now rewrite !place_twice|reflexivity]. Qed.
Definition word {U:Set} p:=rename tr(@RadixRAMTrie.word U p).
Definition store {U:Set} t:=rename tr(@RadixRAMTrie.store U t).
Definition val_ {U:Set} x:=rename tr(@RadixRAMTrie.value U x).
Definition m {U:Set} tag(xs:list(term label U)):=node(tr(RadixRAMTrie.New tag))xs.
Lemma word_g {U V:Set} p(f:U->term label V):sub_term f(rename tr(@RadixRAMTrie.word U p))=word p.
Proof. induction p as[|a p IH];[reflexivity|change(digit a(sub_term f(rename tr(RadixRAMTrie.word p)))=digit a(word p));now rewrite IH]. Qed.
Lemma val_g {U V:Set} x(f:U->term label V):sub_term f(rename tr(@RadixRAMTrie.value U x))=val_ x.
Proof. destruct x as[[[s a]e]|];[unfold val_;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];rewrite !word_g|];reflexivity. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(rename tr(@RadixRAMTrie.store U t))=store t.
Proof. induction t;[reflexivity|change(m RadixRAMTrie.Tip[sub_term f(rename tr(RadixRAMTrie.value(Some v)))]=m RadixRAMTrie.Tip[val_(Some v)]);now rewrite val_g|
 change(m RadixRAMTrie.Pair[sub_term f(rename tr(RadixRAMTrie.store t1));sub_term f(rename tr(RadixRAMTrie.store t2))]=m RadixRAMTrie.Pair[store t1;store t2]);now rewrite IHt1,IHt2]. Qed.
Definition bits p:=p++[false;false;false].
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Lemma pad {U:Set} p:forall o:term label U,RadixBackendWire.path pos table(equation(word p)(c Pad[o]))(1+2*length p)(1+2*length p)(back(word(bits p))o).
Proof. induction p as[|a p IH];intro o;[fire|];replace(1+2*length(a::p))with(1+((1+2*length p)+1))by(cbn[length];lia);eapply RadixBackendWire.link with(h:=equation(word p)(c Pad[c(Push a)[o]]));[fire|];eapply RadixBackendWire.link;[apply IH|fire]. Qed.
Lemma discard {U:Set} p (a b:term label U):RadixBackendWire.path pos table(equation(word p)(c Drop[a;b]))(1+length p)(1+length p)(equation a b).
Proof. induction p;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHp]]. Qed.
Lemma get {U:Set} p t(o:term label U):RadixRAMTrie.fits(length p)t->exists d,
 RadixBackendWire.path pos table(read(store t)(word p)o)d d(returned(store t)(val_(RadixRAMTrie.read p t))o) /\ d<=3*length p+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read p t)+8.
Proof. intro Fit;destruct(@RadixRAMTrie.read_path unit p t Fit(var tt))as[d[P Cst]];pose proof(@RadixBackendWire.transferred _ _ _ _ tr(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table(fun _=>eq_refl)trrules _ _ _ _ P)as Run;
 unfold graft,RadixRAMTrie.get,RadixRAMTrie.reply in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !store_g,!val_g,!word_g in Run;exists d;auto. Qed.
Lemma arrword {U V:Set} p(f:U->term label V):sub_term f(rename ar(@RadixRAMArithmetic.word U p))=word p.
Proof. induction p as[|b p IH];[reflexivity|change(digit b(sub_term f(rename ar(RadixRAMArithmetic.word p)))=digit b(word p));now rewrite IH]. Qed.
Definition result op x y:=RadixRAMArithmetic.arithmetic op x y false Eq.
Definition number_out {U:Set} a x y o:=equation(node(ar(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned(RadixRAMArithmetic.flags a)(RadixRAMArithmetic.ordering a))))[word(RadixRAMArithmetic.digits a);word x;word y])(@id(term label U)o).
Lemma calculate {U:Set} op x y(o:term label U):length x=length y->RadixBackendWire.path pos table(calc op(word x)(word y)o)(3*length x+2)(3*length x+2)(number_out(result op x y)x y o).
Proof. intro Len;pose proof(@RadixRAMArithmetic.execute unit op x y false Eq(var tt)Len)as P;pose proof(@RadixBackendWire.transferred _ _ _ _ ar(fun _:unit=>o)RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)arrules _ _ _ _ P)as Run;
 unfold graft,RadixRAMArithmetic.start,RadixRAMArithmetic.ret in Run;cbn[place sub_graph rename sub_term map]in Run;now rewrite !arrword in Run. Qed.
Definition minus x y:=RadixRAMArithmetic.digits(result RadixRAMArithmetic.Minus x y).
Lemma measured x y:length x=length y->number y<=number x->length(minus x y)=length x /\number(minus x y)=number x-number y.
Proof. intros Len Ord;destruct(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus x y false Eq Len)as[W[_ H]];
 change(length(minus x y)=length x)in W;unfold RadixRAMArithmetic.numerical in H;fold(result RadixRAMArithmetic.Minus x y)in H;fold(minus x y)in H;
 pose proof(word_range(minus x y))as Bound;rewrite W in Bound;destruct(RadixRAMArithmetic.flags(result RadixRAMArithmetic.Minus x y));cbn[Nat.b2n]in H;split;auto;lia. Qed.
Definition closed_tag b:=RadixRAMTrie.R.Small b false false false false false false.
Definition point {U:Set} t m b p k n(o:term label U):=finish b(store t)(store m)(word p)(word k)(word n)o.
Theorem resolve {U:Set} f p t z s cl e name(o:term label U):
 RadixRAMTrie.fits(length(bits p))t->RadixRAMTrie.fits(length s)z->
 RadixRAMTrie.read(bits p)t=Some(closed_tag false,s,s)->RadixRAMTrie.read s z=Some(closed_tag cl,name,e)->
 length s=f->length e=f->length name=f->number s<=number e->
 exists len d,length len=f /\number len=number e-number s /\RadixBackendWire.path pos table(fetch(word p)(store t)(store z)o)d d(point t z cl s name len o) /\d<=5*length p+15*f+35.
Proof. intros T Z Read0 Read1 S E N Ord;set(len:=minus e s);destruct(@measured e s ltac:(lia)Ord)as[WL Num];fold len in WL,Num;
 destruct(@get U(bits p)t(c OnAlias[store z;o])T)as[a[P Cp]];rewrite Read0 in P,Cp;
 destruct(@get U s z(c OnToken[store t;word s;o])Z)as[b[Q Cq]];rewrite Read1 in Q,Cq;
 set(rest:=c(Measure cl)[word name;store t;store z;o]);pose proof(@calculate U RadixRAMArithmetic.Minus e s rest ltac:(lia))as Calc;
 exists len;eexists;split;[lia|];split;[exact Num|];split.
 - unfold fetch;eapply RadixBackendWire.link;[apply pad|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact P|];do 2(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[exact Q|];do 2(eapply RadixBackendWire.link;[fire|]);eapply RadixBackendWire.link;[exact Calc|];eapply RadixBackendWire.link;[fire|apply discard].
 - cbn[RadixRAMTrie.entry_fee]in Cp,Cq;unfold bits in Cp;rewrite length_app in Cp;cbn[length]in Cp;lia. Qed.
Print Assumptions resolve.
