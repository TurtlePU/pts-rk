From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetAdd NetVector NetALU PRAMNames RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryExpr.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryPointRun RadixOrdinaryMaterialRun RadixOrdinaryLift RadixRAMArithmetic RadixRAMTrie RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition word {U:Set} p:=rename K(@RadixOrdinaryPointRun.word U p).
Definition store {U:Set} t:=rename K(@RadixOrdinaryPointRun.store U t).
Definition wnode h:=K(RadixOrdinaryPoint.hd h).
Definition recipe_graph {U:Set} r:=match r with RadixOrdinaryMaterialRun.At p=>node(recipe RadixOrdinaryMaterial.Leaf)[@word U p]
 |RadixOrdinaryMaterialRun.Pair p q=>node(recipe RadixOrdinaryMaterial.Product)[word p;word q]|RadixOrdinaryMaterialRun.Reserved p=>node(recipe RadixOrdinaryMaterial.Sentinel)[word p]end.
Lemma word_g {U V:Set} p(f:U->term label V):sub_term f(@word U p)=word p.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryPointRun.word X p));intros;apply RadixOrdinaryPointRun.word_g. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(@store U t)=store t.
Proof. apply(@RadixOrdinaryLift.ground _ _ _ _ K(fun X=>@RadixOrdinaryPointRun.store X t));intros;apply RadixOrdinaryPointRun.store_g. Qed.
Definition small_tag:=RadixOrdinaryPointRun.closed_tag.
Record row:=Row{raw:list bool;start:list bool;end_:list bool;identity:list bool;closed:bool}.
Definition extent q:=RadixOrdinaryPointRun.minus(end_ q)(start q).
Definition present w f t z a:=length(raw a)=w /\RadixRAMTrie.fits(length(RadixOrdinaryPointRun.bits(raw a)))t /\RadixRAMTrie.fits(length(start a))z /\
 RadixRAMTrie.read(RadixOrdinaryPointRun.bits(raw a))t=Some(small_tag false,start a,start a) /\RadixRAMTrie.read(start a)z=Some(small_tag(closed a),identity a,end_ a) /\
 length(start a)=f /\length(end_ a)=f /\length(identity a)=f /\number(start a)<=number(end_ a).
Definition fetched {U:Set} q t z(o:term label U):=equation(node(pc(RadixOrdinaryPoint.Found(closed q)))[store t;store z;word(start q);word(identity q);word(extent q)])o.
Lemma point {U:Set} w f t z q(o:term label U):present w f t z q->exists d,
 RadixBackendWire.path pos table(fetch(word(raw q))(store t)(store z)o)d d(fetched q t z o) /\d<=5*w+15*f+35.
Proof. intros[L[T[Z[P[Q[S[E[N Ord]]]]]]]];destruct(@RadixOrdinaryPointRun.resolve unit f(raw q)t z(start q)(closed q)(end_ q)(identity q)(var tt)T Z P Q S E N Ord)as(len&d&Width&Num&Run&Cost).
 destruct(@RadixOrdinaryPointRun.measured(end_ q)(start q)ltac:(lia)Ord)as[Leq Neq];assert(G:len=extent q)by(apply RadixRAMTrie.digits_unique;unfold extent;lia);subst len.
 pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>o)RadixOrdinaryPoint.pos pos RadixOrdinaryPoint.table table(fun _=>eq_refl)older _ _ _ _ Run)as Path;
 change(RadixBackendWire.path pos table(fetch(sub_term(fun _:unit=>o)(word(raw q)))(sub_term(fun _:unit=>o)(store t))(sub_term(fun _:unit=>o)(store z))o)d d
 (equation(node(pc(RadixOrdinaryPoint.Found(closed q)))[sub_term(fun _:unit=>o)(store t);sub_term(fun _:unit=>o)(store z);sub_term(fun _:unit=>o)(word(start q));sub_term(fun _:unit=>o)(word(identity q));sub_term(fun _:unit=>o)(word(extent q))])o))in Path;rewrite !word_g,!store_g in Path;exists d;split;[exact Path|lia]. Qed.
Definition ra z:=K(RadixOrdinaryPoint.ar z).
Lemma ar_rules p n:table(ra p)(ra n)=option_map(place ra)(RadixRAMArithmetic.table p n).
Proof. unfold ra;rewrite older,RadixOrdinaryPointRun.arrules;destruct(RadixRAMArithmetic.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma ar_word {U V:Set} p(f:U->term label V):sub_term f(rename ra(@RadixRAMArithmetic.word U p))=word p.
Proof. induction p as[|a p IH];[reflexivity|change(node(wnode(Digit a))[sub_term f(rename ra(RadixRAMArithmetic.word p))]=node(wnode(Digit a))[word p]);now rewrite IH]. Qed.
Definition sum x y:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Plus x y true Eq.
Definition sum_word x y:=RadixRAMArithmetic.digits(sum x y).
Definition sum_out {U:Set} x y(o:term label U):=equation(node(ar(RadixRAMArithmetic.Returned(RadixRAMArithmetic.flags(sum x y))(RadixRAMArithmetic.ordering(sum x y))))[word(sum_word x y);word x;word y])o.
Lemma add1 {U:Set} x y(o:term label U):length x=length y->RadixBackendWire.path pos table(plus1(word x)(word y)o)(3*length x+2)(3*length x+2)(sum_out x y o).
Proof. intro L;pose proof(@RadixRAMArithmetic.execute unit RadixRAMArithmetic.Plus x y true Eq(var tt)L)as P;pose proof(@RadixBackendWire.transferred _ _ _ _ ra(fun _:unit=>o)RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)ar_rules _ _ _ _ P)as Run;
 unfold graft,RadixRAMArithmetic.start,RadixRAMArithmetic.ret in Run;cbn [place sub_graph rename sub_term map]in Run;now rewrite !ar_word in Run. Qed.
Lemma plus_exact x y:length x=length y->number x+number y+1<2^length x->length(sum_word x y)=length x /\number(sum_word x y)=1+number x+number y.
Proof. intros Width Fit;destruct(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Plus x y true Eq Width)as[W[_ H]];change(length(sum_word x y)=length x)in W;unfold RadixRAMArithmetic.numerical in H;fold(sum x y)in H;fold(sum_word x y)in H;destruct(RadixRAMArithmetic.flags(sum x y));cbn[Nat.b2n]in H;split;auto;lia. Qed.
Lemma discard {U:Set} p(a b:term label U):RadixBackendWire.path pos table(equation(word p)(keep a b))(1+length p)(1+length p)(equation a b).
Proof. induction p;[apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|exact IHp]]. Qed.
Inductive expr:=One(a:row)|Two(a b:row).
Definition input {U:Set} e:=match e with One a=>c At[@word U(raw a)]|Two a b=>c Pair[word(raw a);word(raw b)]end.
Definition material e:=match e with One a=>RadixOrdinaryMaterialRun.At(start a)|Two a b=>RadixOrdinaryMaterialRun.Pair(start a)(start b)end.
Definition id_term {U:Set} e:=match e with One a=>c Single[@word U(identity a)]|Two a b=>c Both[word(identity a);word(identity b)]end.
Definition size_word e:=match e with One a=>extent a|Two a b=>sum_word(extent a)(extent b)end.
Definition known_closed e:=match e with One a=>closed a|Two _ _=>false end.
Definition state {U:Set} e t z(o:term label U):=returned(known_closed e)(store t)(store z)(recipe_graph(material e))(id_term e)(word(size_word e))o.
Definition valid w f t z e:=match e with One a=>present w f t z a|Two a b=>present w f t z a /\present w f t z b end.
Lemma row_width w f t z a:present w f t z a->length(extent a)=f.
Proof. intros[_[_[_[_[_[S[E[N Ord]]]]]]]];unfold extent;rewrite(proj1(@RadixOrdinaryPointRun.measured(end_ a)(start a)ltac:(lia)Ord));exact E. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Theorem evaluate {U:Set} w f t z e(o:term label U):valid w f t z e->exists d,RadixBackendWire.path pos table(get(input e)(store t)(store z)o)d d(state e t z o) /\d<=10*w+35*f+78.
Proof. destruct e as[a|a b];[intro A|intros[A B]].
 - destruct(@point U w f t z a(c Atom[o])A)as[d[P Cst]];eexists;split;[eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact P|fire]|lia].
 - set(r:=recipe_graph(RadixOrdinaryMaterialRun.Pair(start a)(start b)):term label U);set(i:=@id_term U(Two a b));set(cnt:=c Sum[store t;store z;r;i;o]).
   destruct(@point U w f t z a(c Left[word(raw b);o])A)as[d[P Cp]];destruct(@point U w f t z b(c Right[word(start a);word(identity a);word(extent a);o])B)as[h[Q Cq]];
   pose proof(@row_width w f t z a A)as L;pose proof(@row_width w f t z b B)as M;pose proof(@add1 U(extent a)(extent b)cnt ltac:(lia))as S;
   eexists;split.
   + eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact P|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Q|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact S|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[apply discard|apply discard].
   + rewrite L,M;lia. Qed.
Print Assumptions evaluate.
