From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetALU PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryJobHost.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryDecideNative RadixOrdinaryDecisionRun RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition word {U:Set} w:=rename native_mem(@RadixRAMTrie.word U w).
Definition store {U:Set} t:=rename native_mem(@RadixRAMTrie.store U t).
Definition val_ {U:Set} x:=rename native_mem(@RadixRAMTrie.value U x).
Definition m {U:Set} k(xs:list(term label U)):=node(native_mem(RadixRAMTrie.New k))xs.
Definition reply {U:Set} t x(o:term label U):=equation(m RadixRAMTrie.Reply[t;x])o.
Definition out {U:Set} b synth t z(o:term label U):=equation(node(Ord(RadixOrdinaryJob.Answer b))[synth;t;z])o.
Lemma word_g {U V:Set} w(f:U->term label V):sub_term f(rename native_mem(@RadixRAMTrie.word U w))=word w.
Proof. induction w as[|a w IH];[reflexivity|change(digit a(sub_term f(rename native_mem(RadixRAMTrie.word w)))=digit a(word w));now rewrite IH]. Qed.
Lemma val_g {U V:Set} x(f:U->term label V):sub_term f(rename native_mem(@RadixRAMTrie.value U x))=val_ x.
Proof. destruct x as[[[s a]e]|];[unfold val_;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];rewrite !word_g|];reflexivity. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(rename native_mem(@RadixRAMTrie.store U t))=store t.
Proof. induction t;[reflexivity|change(m RadixRAMTrie.Tip[sub_term f(rename native_mem(RadixRAMTrie.value(Some v)))]=m RadixRAMTrie.Tip[val_(Some v)]);now rewrite val_g|
 change(m RadixRAMTrie.Pair[sub_term f(rename native_mem(RadixRAMTrie.store t1));sub_term f(rename native_mem(RadixRAMTrie.store t2))]=m RadixRAMTrie.Pair[store t1;store t2]);now rewrite IHt1,IHt2]. Qed.
Lemma get {U:Set} p t(o:term label U):RadixRAMTrie.fits(length p)t->exists d,
 RadixBackendWire.path pos table(read(store t)(word p)o)d d(reply(store t)(val_(RadixRAMTrie.read p t))o) /\ d<=3*length p+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read p t)+8.
Proof. intro Fit;destruct(@RadixRAMTrie.read_path unit p t Fit(var tt))as[d[P Cst]];pose proof(@RadixBackendWire.transferred _ _ _ _ native_mem(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table mem_pos mem_table _ _ _ _ P)as Run;
 unfold graft,RadixRAMTrie.get,RadixRAMTrie.reply in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !store_g,!val_g,!word_g in Run;exists d;auto. Qed.
Definition subfield:=RadixOrdinaryDecideNative.subfield.
Definition diff:=RadixOrdinaryDecideNative.difference.
Definition returned {U:Set} x y(o:term label U):=equation(node(ap(RadixRAMArithmetic.Returned(RadixRAMArithmetic.flags(subfield x y))(number x?=number y)))[word(diff x y);word x;word y])o.
Lemma oldword {U V:Set} p(f:U->term label V):sub_term f(rename K(@RadixOrdinaryDecideNative.word U p))=word p.
Proof. induction p as[|a p IH];[reflexivity|change(digit a(sub_term f(rename K(RadixOrdinaryDecideNative.word p)))=digit a(word p));now rewrite IH]. Qed.
Lemma minus_ {U:Set} x y(o:term label U):length x=length y->RadixBackendWire.path pos table(cmp(word x)(word y)o)(3*length x+2)(3*length x+2)(returned x y o).
Proof. intro L;pose proof(@RadixOrdinaryDecideNative.subtract unit x y(var tt)L)as P;pose proof(@RadixOrdinaryLift.active _ _ _ _ K(fun _:unit=>o)RadixOrdinaryDecide.pos pos RadixOrdinaryDecide.table table(fun _=>eq_refl)older _ _ _ _ P)as Run;
 unfold graft,RadixOrdinaryDecideNative.sub_,RadixOrdinaryDecideNative.returned in Run;cbn[place sub_graph rename sub_term map]in Run;now rewrite !oldword in Run. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Fixpoint plusbit bs c:=match bs with []=>[]|b::p=>xorb b c::plusbit p(b&&c)end.
Lemma plusbit_length p:forall c,length(plusbit p c)=length p. Proof. induction p;intros;cbn;auto. Qed.
Lemma plusbit_value p:forall c,number p+Nat.b2n c<2^length p->number(plusbit p c)=number p+Nat.b2n c.
Proof. induction p as[|b p IH];intros k;[destruct k;cbn;lia|destruct k,b;cbn[plusbit length number Nat.b2n andb xorb Nat.pow];intros;rewrite IH;cbn[Nat.b2n];lia]. Qed.
Lemma copy {U:Set} p:forall b(o:term label U),RadixBackendWire.path pos table(equation(word p)(c(Dup b)[o]))(1+2*length p)(1+2*length p)(equation(c Twin[word p;word(plusbit p b)])o).
Proof. induction p as[|a p IH];intros b o;[fire|];replace(1+2*length(a::p))with(1+((1+2*length p)+1))by(cbn[length];lia);
 eapply RadixBackendWire.link with(h:=equation(word p)(c(Dup(a&&b))[c(Emit a(xorb a b))[o]]));[fire|];eapply RadixBackendWire.link;[apply IH|fire]. Qed.
Lemma dispose {U:Set} p:forall a b:term label U,RadixBackendWire.path pos table(equation(word p)(prev RadixOrdinaryDecide.Clear[a;b]))(1+length p)(1+length p)(equation a b).
Proof. induction p;intros a0 b;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHp]]. Qed.
Fixpoint expense(xs:list(list bool)):=match xs with []=>0|w::ys=>(1+length w)+expense ys end.
Lemma clears {U:Set} xs(a b:term label U):RadixBackendWire.path pos table(clear(map word xs)a b)(expense xs)(expense xs)(equation a b).
Proof. induction xs as[|p xs IH];[apply RadixBackendWire.idle|];cbn [expense];unfold clear in *;cbn [map releases];destruct(releases(map word xs)a b)as[l r];eapply RadixBackendWire.link;[apply dispose|exact IH]. Qed.
Lemma finish {U:Set} yes synth t z(o:term label U):let '(a,b):=final yes synth t z o in RadixBackendWire.path pos table(equation a b)1 1(out yes synth t z o).
Proof. fire. Qed.
Print Assumptions minus_.
