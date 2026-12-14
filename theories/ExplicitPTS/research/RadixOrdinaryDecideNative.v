From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryDecide.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryStageRun RadixOrdinaryExprRun RadixOrdinaryPointRun RadixOrdinaryReduceRun RadixOrdinaryShift RadixOrdinaryMaterialRun RadixOrdinaryLift.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition word {U:Set} p:=rename K(@RadixOrdinaryStageRun.word U p).
Definition store {U:Set} t:=rename K(@RadixOrdinaryStageRun.store U t).
Definition packet {U:Set} r:=rename reduce(@RadixOrdinaryReduceRun.packet U r).
Definition idterm {U:Set} a:=rename K(@RadixOrdinaryStageRun.ids U a).
Definition rterm {U:Set} a:=rename K(@RadixOrdinaryStageRun.recp U a).
Definition end_ {U:Set} t z(o:term label U):=c Final[store t;store z;o].
Definition restored {U:Set} yes synth t z o:=@out U yes(store synth)(store t)(store z)o.
Lemma expr p n g:RadixOrdinaryExpr.table p n=Some g->table(K(RadixOrdinaryStage.E p))(K(RadixOrdinaryStage.E n))=Some(place(fun s=>K(RadixOrdinaryStage.E s))g).
Proof. intro P;pose proof(RadixOrdinaryStage.older p n)as H;rewrite P in H;pose proof(@older _ _ _ H)as G;now rewrite place_twice in G. Qed.
Lemma point p n g:RadixOrdinaryPoint.table p n=Some g->table(office p)(office n)=Some(place office g).
Proof. intro P;pose proof(RadixOrdinaryExpr.older p n)as H;rewrite P in H;pose proof(@expr _ _ _ H)as G;now rewrite place_twice in G. Qed.
Lemma native p n g:RadixOrdinaryReduce.table p n=Some g->table(reduce p)(reduce n)=Some(place reduce g).
Proof. intro P;pose proof(RadixOrdinaryPoint.older p n)as H;rewrite P in H;pose proof(@point _ _ _ H)as G;now rewrite place_twice in G. Qed.
Definition num s:=office(RadixOrdinaryPoint.ar s).
Lemma num_rules p n g:RadixRAMArithmetic.table p n=Some g->table(num p)(num n)=Some(place num g).
Proof. intro P;pose proof(RadixOrdinaryPointRun.arrules p n)as H;rewrite P in H;pose proof(@point _ _ _ H)as G;now rewrite place_twice in G. Qed.
Lemma oldword {U V:Set} p(f:U->term label V):sub_term f(rename num(@RadixRAMArithmetic.word U p))=word p.
Proof. induction p as[|a p IH];[reflexivity|change(digit a(sub_term f(rename num(RadixRAMArithmetic.word p)))=digit a(word p));now rewrite IH]. Qed.
Definition subfield x y:=RadixOrdinaryPointRun.result RadixRAMArithmetic.Minus x y.
Definition difference x y:=RadixRAMArithmetic.digits(subfield x y).
Definition sub_ {U:Set} x y(o:term label U):=equation(word x)(node(ar(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[word y;o]).
Definition returned {U:Set} x y(o:term label U):=equation(node(ar(RadixRAMArithmetic.Returned(RadixRAMArithmetic.flags(subfield x y))(number x?=number y)))[word(difference x y);word x;word y])o.
Lemma subtract {U:Set} x y(o:term label U):length x=length y->RadixBackendWire.path pos table(sub_ x y o)(3*length x+2)(3*length x+2)(returned x y o).
Proof. intro L;pose proof(@RadixRAMArithmetic.execute unit RadixRAMArithmetic.Minus x y false Eq(var tt)L)as P;pose proof(@RadixOrdinaryLift.active _ _ _ _ num(fun _:unit=>o)RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)num_rules _ _ _ _ P)as Run;
 unfold graft,RadixRAMArithmetic.start,RadixRAMArithmetic.ret in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !oldword in Run;fold(subfield x y)in Run;
 destruct(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus x y false Eq L)as[_[C _]];fold(subfield x y)in C;change(RadixRAMArithmetic.terminal_order Eq(number x)(number y))with(match number x?=number y with Eq=>Eq|Lt=>Lt|Gt=>Gt end)in C;
 unfold returned;destruct(number x?=number y);cbn in C;rewrite C in Run;exact Run. Qed.
Lemma dwidth x y:length x=length y->length(difference x y)=length x.
Proof. intro L;exact(proj1(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus x y false Eq L)). Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Definition cleaned {U:Set} a n:=forall x y:term label U,RadixBackendWire.path pos table(equation a(clean x y))n n(equation x y).
Lemma word_clean {U:Set} w:@cleaned U(word w)(1+length w).
Proof. induction w;intros x y;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHw]]. Qed.
Definition light {U:Set} f(x:term label U):=exists d,d<=2*f+3 /\cleaned x d.
Lemma light_word {U:Set} f w:length w<=f->@light U f(word w).
Proof. intro L;exists(1+length w);split;[lia|apply word_clean]. Qed.
Lemma empty_clear {U:Set} f xs:Forall(light f)xs->forall a b:term label U,exists d,
 RadixBackendWire.path pos table(clear xs a b)d d(equation a b) /\d<=length xs*(2*f+3).
Proof. induction 1 as[|x xs[d[Bound D]]All IH];intros a b;[exists 0;split;[constructor|lia]|];
 destruct(IH a b)as[h[P Ch]];unfold clear in P|-*;cbn[release];destruct(release xs a b)as[l r];exists(d+h);split;[eapply RadixBackendWire.link;[apply D|exact P]|cbn[length Nat.mul];lia]. Qed.
Lemma single_clean {U:Set} kind xs (b:term label U) n: (kind=nm RadixOrdinaryExpr.Single \/kind=recp RadixOrdinaryMaterial.Leaf \/ kind=recp RadixOrdinaryMaterial.Sentinel)->cleaned b n->xs=[b]->cleaned(node kind xs)(1+n).
Proof. intros [H|[H|H]] P X;subst kind xs;intros x y;eapply RadixBackendWire.step with(v:=1);first[apply RadixBackendWire.firing;reflexivity|apply P]. Qed.
Lemma double_clean {U:Set} kind(a b:term label U)n h:(kind=nm RadixOrdinaryExpr.Both \/kind=recp RadixOrdinaryMaterial.Product)->cleaned a n->cleaned b h->cleaned(node kind[a;b])(1+(n+h)).
Proof. intros [H|H] P Q;subst kind;intros x y;eapply RadixBackendWire.step with(v:=1);first[apply RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.link;[apply P|apply Q]]. Qed.
Lemma pword {U V:Set} p(f:U->term label V):sub_term f(rename reduce(@RadixOrdinaryReduce.word U p))=word p.
Proof. induction p as[|b p IH];[reflexivity|change(digit b(sub_term f(rename reduce(RadixOrdinaryReduce.word p)))=digit b(word p));now rewrite IH]. Qed.
Lemma pword0 {U:Set} p:rename reduce(@RadixOrdinaryReduce.word U p)=word p.
Proof. rewrite <-(term_id(rename reduce(@RadixOrdinaryReduce.word U p)));apply pword. Qed.
Lemma pack_at {U:Set} p:@packet U(RadixOrdinaryMaterialRun.At p)=node(recp RadixOrdinaryMaterial.Leaf)[word p].
Proof. change(node(recp RadixOrdinaryMaterial.Leaf)[rename reduce(@RadixOrdinaryReduce.word U p)]=node(recp RadixOrdinaryMaterial.Leaf)[word p]);now rewrite pword0. Qed.
Lemma pack_pair {U:Set} p q:@packet U(RadixOrdinaryMaterialRun.Pair p q)=node(recp RadixOrdinaryMaterial.Product)[word p;word q].
Proof. change(node(recp RadixOrdinaryMaterial.Product)[rename reduce(@RadixOrdinaryReduce.word U p);rename reduce(RadixOrdinaryReduce.word q)]=node(recp RadixOrdinaryMaterial.Product)[word p;word q]);now rewrite !pword0. Qed.
Lemma pack_fresh {U:Set} p:@packet U(RadixOrdinaryMaterialRun.Reserved p)=node(recp RadixOrdinaryMaterial.Sentinel)[word p].
Proof. change(node(recp RadixOrdinaryMaterial.Sentinel)[rename reduce(@RadixOrdinaryReduce.word U p)]=node(recp RadixOrdinaryMaterial.Sentinel)[word p]);now rewrite pword0. Qed.
Definition fit f r:=match r with RadixOrdinaryMaterialRun.At p|RadixOrdinaryMaterialRun.Reserved p=>length p=f|RadixOrdinaryMaterialRun.Pair p q=>length p=f /\length q=f end.
Lemma packet_clean {U:Set} f r:fit f r->@light U f(packet r).
Proof. destruct r as[p|p q|p];cbn[fit];rewrite ?pack_at,?pack_pair,?pack_fresh;intro F;[exists(1+(1+length p))|exists(1+((1+length p)+(1+length q)))|exists(1+(1+length p))];
 split;[lia|apply(@single_clean U _ _ (word p)(1+length p));[auto|apply word_clean|reflexivity]|lia|apply(@double_clean U _ (word p)(word q));[auto|apply word_clean|apply word_clean]|lia|apply(@single_clean U _ _ (word p)(1+length p));[auto|apply word_clean|reflexivity]]. Qed.
Definition id_fit f e:=match e with RadixOrdinaryExprRun.One a=>length(RadixOrdinaryExprRun.identity a)=f|RadixOrdinaryExprRun.Two a b=>length(RadixOrdinaryExprRun.identity a)=f /\length(RadixOrdinaryExprRun.identity b)=f end.
Lemma id_clean {U:Set} f e:id_fit f e->@light U f(idterm e).
Proof. destruct e as[a|a b];cbn[id_fit];intro H;set(x:=RadixOrdinaryExprRun.identity a);fold x in H;[exists(1+(1+length x))|set(y:=RadixOrdinaryExprRun.identity b);fold y in H;exists(1+((1+length x)+(1+length y)))];
 split;[lia|apply(@single_clean U _ _ (word x)(1+length x));[auto|apply word_clean|reflexivity]|lia|apply(@double_clean U _ (word x)(word y));[auto|apply word_clean|apply word_clean]]. Qed.
Definition changed g p:=if g:bool then p++repeat false 5 else repeat false(length p).
Lemma field {U:Set} p:forall g(o:term label U),RadixBackendWire.path pos table(equation(word p)(c(Field g)[o]))(1+2*length p)(1+2*length p)(equation(c Made[word(changed g p)])o).
Proof. induction p as[|b p IH];intros g o;[destruct g;fire|];replace(1+2*length(b::p))with(1+((1+2*length p)+1))by(cbn[length];lia);
 eapply RadixBackendWire.link with(h:=equation(word p)(c(Field g)[c(Push(g && b))[o]]));[fire|];eapply RadixBackendWire.link;[apply IH|destruct g,b;fire]. Qed.
Lemma pad5_value p:number(changed true p)=number p.
Proof. unfold changed;rewrite number_app,RadixRAMBuild.initial_zero,Nat.mul_0_r,Nat.add_0_r;reflexivity. Qed.
Lemma pstore {U V:Set} t(f:U->term label V):sub_term f(rename reduce(@RadixOrdinaryReduce.store U t))=store t.
Proof. pose proof(@RadixOrdinaryLift.ground _ _ U V reduce(fun X=>@RadixOrdinaryReduce.store X t)f(fun X Y k=>@RadixOrdinaryReduceRun.store_g X Y t k))as H;rewrite H.
 unfold store,RadixOrdinaryStageRun.store,RadixOrdinaryExprRun.store,RadixOrdinaryPointRun.store,RadixOrdinaryReduce.store,RadixOrdinaryMaterial.store,RadixRAMContract.store,RadixRAMCursor.store,RadixRAMPaths.store,RadixRAMLiteral.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma packet_g {U V:Set} r(f:U->term label V):sub_term f(@packet U r)=packet r.
Proof. unfold packet;apply(@RadixOrdinaryLift.ground _ _ _ _ reduce(fun X=>@RadixOrdinaryReduceRun.packet X r));intros;apply RadixOrdinaryReduceRun.packet_g. Qed.
Lemma written {U:Set} a:@rterm U a=packet(RadixOrdinaryExprRun.material a).
Proof. destruct a as[q|q r];[change(node(recp RadixOrdinaryMaterial.Leaf)[@word U(RadixOrdinaryExprRun.start q)]=node(recp RadixOrdinaryMaterial.Leaf)[rename reduce(RadixOrdinaryReduce.word(RadixOrdinaryExprRun.start q))])|change(node(recp RadixOrdinaryMaterial.Product)[@word U(RadixOrdinaryExprRun.start q);word(RadixOrdinaryExprRun.start r)]=node(recp RadixOrdinaryMaterial.Product)[rename reduce(RadixOrdinaryReduce.word(RadixOrdinaryExprRun.start q));rename reduce(RadixOrdinaryReduce.word(RadixOrdinaryExprRun.start r))])];now rewrite !pword0. Qed.
Print Assumptions empty_clear.
