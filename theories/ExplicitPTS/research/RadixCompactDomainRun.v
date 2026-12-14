From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetAdd NetVector NetALU PRAMNames Intervals ClosedTarget CompactRecords RAMLayout RAMPlacement RAMDeclarations RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixCompactDomain.
From PTSrk.ExplicitPTS.research Require RadixRAMPaths RadixBackendIndexed.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition word {U:Set} w:=rename mem(@RadixRAMTrie.word U w).
Definition store {U:Set} t:=rename mem(@RadixRAMTrie.store U t).
Definition val_ {U:Set} x:=rename mem(@RadixRAMTrie.value U x).
Definition m {U:Set} k(xs:list(term label U)):=node(mem(RadixRAMTrie.New k))xs.
Definition reply {U:Set} t x(o:term label U):=equation(m RadixRAMTrie.Reply[t;x])o.
Lemma word_g {U V:Set} w(f:U->term label V):sub_term f(rename mem(@RadixRAMTrie.word U w))=word w.
Proof. induction w as[|a w IH];[reflexivity|change(digit a(sub_term f(rename mem(RadixRAMTrie.word w)))=digit a(word w));now rewrite IH]. Qed.
Lemma val_g {U V:Set} x(f:U->term label V):sub_term f(rename mem(@RadixRAMTrie.value U x))=val_ x.
Proof. destruct x as[[[s a]e]|];[unfold val_;cbn[RadixRAMTrie.value RadixRAMTrie.payload rename sub_term map];rewrite !word_g|];reflexivity. Qed.
Lemma store_g {U V:Set} t(f:U->term label V):sub_term f(rename mem(@RadixRAMTrie.store U t))=store t.
Proof. induction t;[reflexivity|change(m RadixRAMTrie.Tip[sub_term f(rename mem(RadixRAMTrie.value(Some v)))]=m RadixRAMTrie.Tip[val_(Some v)]);now rewrite val_g|
 change(m RadixRAMTrie.Pair[sub_term f(rename mem(RadixRAMTrie.store t1));sub_term f(rename mem(RadixRAMTrie.store t2))]=m RadixRAMTrie.Pair[store t1;store t2]);now rewrite IHt1,IHt2]. Qed.
Lemma get {U:Set} p t(o:term label U):RadixRAMTrie.fits(length p)t->exists d,
 RadixBackendWire.path pos table(read(store t)(word p)o)d d(reply(store t)(val_(RadixRAMTrie.read p t))o) /\ d<=3*length p+2*RadixRAMTrie.entry_fee(RadixRAMTrie.read p t)+8.
Proof. intro Fit;destruct(@RadixRAMTrie.read_path unit p t Fit(var tt))as[d[P Cst]];pose proof(@RadixBackendWire.transferred _ _ _ _ mem(fun _:unit=>o)RadixRAMTrie.pos pos RadixRAMTrie.table table (fun _=>eq_refl) mem_table _ _ _ _ P)as Run;
 unfold graft,RadixRAMTrie.get,RadixRAMTrie.reply in Run;cbn [place sub_graph rename sub_term map]in Run;rewrite !store_g,!val_g,!word_g in Run;exists d;auto. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Fixpoint plusbit bs c:=match bs with []=>[]|b::p=>xorb b c::plusbit p(b&&c)end.
Lemma plusbit_length p:forall c,length(plusbit p c)=length p. Proof. induction p;intros;cbn;auto. Qed.
Lemma plusbit_value p:forall c,number p+Nat.b2n c<2^length p->number(plusbit p c)=number p+Nat.b2n c.
Proof. induction p as[|b p IH];intros k;[destruct k;cbn;lia|destruct k,b;cbn[plusbit length number Nat.b2n andb xorb Nat.pow];intros;rewrite IH;cbn[Nat.b2n];lia]. Qed.
Lemma copy {U:Set} p:forall b(o:term label U),RadixBackendWire.path pos table(equation(word p)(c(Dup b)[o]))(1+2*length p)(1+2*length p)(equation(c Twin[word p;word(plusbit p b)])o).
Proof. induction p as[|a p IH];intros b o;[fire|];replace(1+2*length(a::p))with(1+((1+2*length p)+1))by(cbn[length];lia);
 eapply RadixBackendWire.link with(h:=equation(word p)(c(Dup(a&&b))[c(Emit a(xorb a b))[o]]));[fire|];eapply RadixBackendWire.link;[apply IH|fire]. Qed.
Lemma dispose {U:Set} p:forall a b:term label U,RadixBackendWire.path pos table(equation(word p)(c Clear[a;b]))(1+length p)(1+length p)(equation a b).
Proof. induction p;intros a0 b;[fire|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;reflexivity|apply IHp]]. Qed.
Fixpoint expense(xs:list(list bool)):=match xs with []=>0|w::ys=>(1+length w)+expense ys end.
Lemma clears {U:Set} xs(a b:term label U):RadixBackendWire.path pos table(clear(map word xs)a b)(expense xs)(expense xs)(equation a b).
Proof. induction xs as[|p xs IH];[apply RadixBackendWire.idle|];cbn [expense];unfold clear in *;cbn [map releases];destruct(releases(map word xs)a b)as[l r];eapply RadixBackendWire.link;[apply dispose|exact IH]. Qed.
Lemma stmt_word {U V:Set} p(f:U->term label V):sub_term f(rename K(@RadixRAMStatements.word U p))=word p.
Proof. induction p as[|a p IH];[reflexivity|change(digit a(sub_term f(rename K(RadixRAMStatements.word p)))=digit a(word p));now rewrite IH]. Qed.
Lemma stmt_store {U V:Set} t(f:U->term label V):sub_term f(rename K(@RadixRAMStatements.store U t))=store t.
Proof. pose proof(@RadixRAMStatements.child_store U U t(@var _ _))as E;rewrite term_id in E;rewrite <-E;unfold RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;apply store_g. Qed.
Definition answer {U:Set} k t n(o:term label U):=match k with None=>equation(c Invalid[store t;word n])o|Some p=>equation(c Valid[store t;word n;word p])o end.
Definition retrieved {U:Set} opt t n id(o:term label U):=match opt with Some p=>equation(node(name Found)[store t;word n;word id;word p])(c Take[o])|None=>equation(node(name Missing)[store t;word n;word id])(c Take[o])end.
Lemma lookup {U:Set} w rs t n id(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->exists opt d,
 RadixBackendWire.path pos table(select(store t)(word n)(word id)o)d d(retrieved opt t n id o) /\
 (match opt with Some p=>length p=w /\number id<number n /\number p=statement_address(map RadixBackendIndexed.decoded rs)0(number n)(number id)|None=>number n<=number id end) /\d<=27*w+41.
Proof. intros M T N I;destruct(@RadixRAMStatements.declaration unit w rs t n id(var tt)M T N I)as[opt[d[P[C D]]]];
 pose proof(@RadixBackendWire.transferred _ _ _ _ K(fun _:unit=>c Take[o])RadixRAMStatements.pos pos RadixRAMStatements.table table(fun _=>eq_refl)native _ _ _ _ P)as Run;
 unfold graft,RadixRAMStatements.response,RadixRAMStatements.choose,RadixRAMStatements.found,RadixRAMStatements.missing in Run;destruct opt as[p|];cbn[place sub_graph rename sub_term map]in Run;rewrite !stmt_word,!stmt_store in Run;[exists(Some p),d|exists None,d];split;[exact Run|auto|exact Run|auto]. Qed.
Definition at_kind {U:Set} s x e p t n(o:term label U):=equation(val_(Some(s,x,e)))(c Head[store t;word(plusbit p true);word n;o]).
Lemma inspect {U:Set} w t n id p s x e(o:term label U):RadixRAMTrie.fits w t->length id=w->length p=w->length x=w->length e=w->RadixRAMTrie.read p t=Some(s,x,e)->
 exists d,RadixBackendWire.path pos table(retrieved(Some p)t n id o)d d(at_kind s x e p t n o) /\ d<=10*w+16.
Proof. intros Fit I P X E Read;
 pose proof(@clears U[id](word p)(c(Dup true)[c Open[store t;word n;o]]))as Drop;
 destruct(@get U p t(c Root[word(plusbit p true);word n;o])ltac:(now rewrite P))as[g[Grab C]];rewrite Read in Grab,C;
 eexists;split;[eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Drop|];eapply RadixBackendWire.link;[apply copy|];eapply RadixBackendWire.link;[fire|];eapply RadixBackendWire.link;[exact Grab|fire]|cbn[RadixRAMTrie.entry_fee]in C;cbn[expense];lia]. Qed.
Lemma choose_domain {U:Set} w s x e p t n(o:term label U):length x=w->length e=w->length p=w->exists d,
 RadixBackendWire.path pos table(at_kind s x e p t n o)d d(answer(if pi s then Some(plusbit p true)else None)t n o) /\d<=3*w+4.
Proof. intros X E P;destruct(pi s)eqn:Kind.
 - pose proof(@clears U[x;e](c Valid[store t;word n;word(plusbit p true)])o)as Cl;
   eexists;split;[eapply RadixBackendWire.link with(h:=clear[word x;word e](c Valid[store t;word n;word(plusbit p true)])o);[apply RadixBackendWire.one,RadixBackendWire.firing;cbn -[pi];now rewrite Kind|exact Cl]|cbn[expense];lia].
 - pose proof(@clears U[x;e;plusbit p true](c Invalid[store t;word n])o)as Cl;
   eexists;split;[eapply RadixBackendWire.link with(h:=clear[word x;word e;word(plusbit p true)](c Invalid[store t;word n])o);[apply RadixBackendWire.one,RadixBackendWire.firing;cbn -[pi];now rewrite Kind|exact Cl]|cbn[expense];rewrite plusbit_length;lia]. Qed.
Definition domain w q v:=match v with ClosedTarget.node prod_tag _ _=>Some(digits w(S q))|_=>None end.
Lemma is_product s a v:RadixBackendScope.scope_tag(s,a)=top(raw_node v)->pi s=match v with ClosedTarget.node prod_tag _ _=>true|_=>false end.
Proof. unfold pi,RadixBackendScope.scope_tag;cbn[fst snd];destruct(RadixBackendScope.F.tag_of s);destruct v;try destruct o;cbn [raw_node top load_arg];try destruct(number a=?0);congruence. Qed.
Theorem declared {U:Set} w rs t n id v(o:term label U):let xs:=map RadixBackendIndexed.decoded rs in let q:=statement_address xs 0(number n)(number id)in
 RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->length rs<2^w->number id<number n->placed xs q(raw_node v)->
 exists d,RadixBackendWire.path pos table(select(store t)(word n)(word id)o)d d(answer(domain w q v)t n o) /\d<=40*w+63.
Proof. intros xs q Raw Uniform N I Size Valid Pl;destruct(@lookup U w rs t n id o Raw Uniform N I)as[[p|][d[Run[H Cost]]]];[destruct H as[P[_ Addr]]|lia];
 destruct(@RadixRAMPaths.row_head w rs q _ Uniform Pl)as[s[x[e[At[Tag[X E]]]]]];change(number p=q)in Addr;
 assert(Read:RadixRAMTrie.read p t=Some(s,x,e))by(rewrite (proj2 Raw) by exact P;now rewrite Addr);
 destruct(@inspect U w t n id p s x e o(proj1 Raw)I P X E Read)as[h[Peek C1]];destruct(@choose_domain U w s x e p t n o X E P)as[k[Last C2]];
 assert(Bound:S q<2^w)by(pose proof(@located_size xs q _ Pl);pose proof(nonempty_size(raw_node v));unfold xs in *;rewrite length_map in *;lia);
 assert(Inc:plusbit p true=digits w(S q))by(apply RadixRAMTrie.digits_unique;[rewrite plusbit_length,digits_length;exact P|rewrite plusbit_value by(change(number p+1<2^length p);rewrite P,Addr,Nat.add_1_r;exact Bound);rewrite digits_number by exact Bound;change(number p+1=S q);now rewrite Addr,Nat.add_1_r]);
 rewrite(@is_product s x v Tag),Inc in Last;exists(d+(h+k));split;[eapply RadixBackendWire.link;[exact Run|];eapply RadixBackendWire.link;[exact Peek|destruct v;try destruct o0;exact Last]|lia]. Qed.
Theorem absent {U:Set} w rs t n id(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->number n<=number id->exists d,
 RadixBackendWire.path pos table(select(store t)(word n)(word id)o)d d(answer None t n o)/\d<=28*w+44.
Proof. intros Raw Width N I Bad;destruct(@lookup U w rs t n id o Raw Width N I)as[[p|][d[Run[H Cost]]]];[lia|];eexists;split;[eapply RadixBackendWire.link;[exact Run|];eapply RadixBackendWire.link;[fire|apply(@clears U[id])]|cbn[expense];lia]. Qed.
Print Assumptions declared.
