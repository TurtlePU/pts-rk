From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec RAMDeclarations RAMFileLayout RAMFrameLanes CompactRecords NetWords NetBits NetAdd NetVector NetALU RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordRequests.
From PTSrk.ExplicitPTS.research Require Import RadixPoolHeadRules.
From PTSrk.ExplicitPTS.research Require RadixPoolBank RadixPoolFlow RadixPoolQuery RadixPoolRawHost RadixPoolHost RadixRAMStatements RadixPositionScan RadixRAMChild RadixRAMPaths RadixRAMBuild RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module W:=RadixBackendWire.
Definition word {U:Set} k:term label U:=rename left(RadixPoolQuery.key k).
Definition mem {U:Set} t:term label U:=rename left(RadixPoolSteps.mstore t).
Definition value {U:Set} r:term label U:=let '(id,arg,e):=r in mm(RadixRAMTrie.Value id)[word arg;word e].
Definition kids s:=right(RadixRAMStatements.child_l s).
Definition signR s:pos(right s)=RadixRAMStatements.pos s:=RadixPoolRawHost.right_sign s.
Lemma word_statement {X Y:Set}(f:X->term label Y)k:sub_term f(rename right(@RadixRAMStatements.word X k))=word k.
Proof. induction k as[|a k IH];[reflexivity|change(node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[sub_term f(rename right(RadixRAMStatements.word k))]=node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[word k]);now rewrite IH]. Qed.
Lemma mem_statement {X Y:Set}(f:X->term label Y)t:sub_term f(rename right(@RadixRAMStatements.store X t))=mem t.
Proof. induction t as[|[[s a]e]|l L r R];[reflexivity| |].
 - change(mm RadixRAMTrie.Tip[mm(RadixRAMTrie.Value s)[sub_term f(rename right(RadixRAMStatements.word a));sub_term f(rename right(RadixRAMStatements.word e))]]=mm RadixRAMTrie.Tip[mm(RadixRAMTrie.Value s)[word a;word e]]);now rewrite !word_statement.
 - change(mm RadixRAMTrie.Pair[sub_term f(rename right(RadixRAMStatements.store l));sub_term f(rename right(RadixRAMStatements.store r))]=mm RadixRAMTrie.Pair[mem l;mem r]);now rewrite L,R. Qed.
Lemma word_child {X Y:Set}(f:X->term label Y)k:sub_term f(rename kids(@RadixRAMChild.word X k))=word k.
Proof. induction k as[|a k IH];[reflexivity|change(node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[sub_term f(rename kids(RadixRAMChild.word k))]=node(left(RadixPoolRawHost.pl(RadixRAMTrie.hd(Digit a))))[word k]);now rewrite IH]. Qed.
Lemma mem_child {X Y:Set}(f:X->term label Y)t:sub_term f(rename kids(@RadixRAMChild.store X t))=mem t.
Proof. pose proof(@RadixRAMStatements.child_store X X t (@var RadixRAMStatements.label X))as Rel;rewrite term_id in Rel;unfold kids;rewrite <-rename_twice,Rel;apply mem_statement. Qed.
Lemma child_value {X:Set} s a e:@RadixRAMChild.val X(Some(s,a,e))=node(RadixRAMChild.tr(RadixRAMTrie.Value s))[RadixRAMChild.word a;RadixRAMChild.word e].
Proof. unfold RadixRAMChild.val;rewrite RadixRAMBuild.val_view;reflexivity. Qed.
Lemma child_table p n:table(kids p)(kids n)=option_map(place kids)(RadixRAMChild.table p n).
Proof. unfold kids;rewrite raw_table,RadixRAMStatements.child_rules;destruct(RadixRAMChild.table p n);[cbn[option_map];now rewrite place_twice|reflexivity]. Qed.
Lemma kind_use s a j:RadixBackendScope.scope_tag(s,a)=eUse j->classify s=Use /\number a=j.
Proof. unfold RadixBackendScope.scope_tag,classify;cbn[fst snd];destruct(RadixBackendScope.F.tag_of s);cbn[load_arg];try destruct(number a=?0);intuition congruence. Qed.
Lemma kind_app s a:RadixBackendScope.scope_tag(s,a)=eApp->classify s=App.
Proof. unfold RadixBackendScope.scope_tag,classify;cbn[fst snd];destruct(RadixBackendScope.F.tag_of s);cbn[load_arg];try destruct(number a=?0);congruence. Qed.
Lemma kind_pi s a:RadixBackendScope.scope_tag(s,a)=rPi->classify s=Pi.
Proof. unfold RadixBackendScope.scope_tag,classify;cbn[fst snd];destruct(RadixBackendScope.F.tag_of s);cbn[load_arg];try destruct(number a=?0);congruence. Qed.
Lemma duplicate {U:Set} k(o:term label U):W.path pos table(equation(word k)(raw(RadixRAMStatements.row RadixBackendIndexed.Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(raw(RadixRAMStatements.row RadixBackendIndexed.Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMStatements.copy unit k(var tt))as E;pose proof(@W.transferred _ _ _ _ right(fun _:unit=>o)RadixRAMStatements.pos pos RadixRAMStatements.table table signR raw_table _ _ _ _ E)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite !word_statement in G;exact G. Qed.
Ltac fire:=apply W.one,W.firing;reflexivity.
Ltac step1:=eapply W.link;[fire|].
Lemma dispose {U:Set} k(a b:term label U):W.path pos table(equation(word k)(discard a b))((1+length k)+1)((1+length k)+1)(equation a b).
Proof. set(o:=cmd After[a;b]);pose proof(@RadixRAMStatements.erase unit k(var tt))as E;pose proof(@W.transferred _ _ _ _ right(fun _:unit=>o)RadixRAMStatements.pos pos RadixRAMStatements.table table signR raw_table _ _ _ _ E)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite !word_statement in G;eapply W.link;[exact G|fire]. Qed.
Lemma canon w k:length k=w->k=digits w(number k).
Proof. intro L;apply RadixRAMTrie.digits_unique;[now rewrite digits_length|rewrite digits_number;[reflexivity|rewrite <-L;apply NetALU.word_range]]. Qed.
Fixpoint jumps {U:Set} j(o:term label U):=match j with 0=>o|S i=>jump(jumps i o)end.
Lemma wire_jumps {X Y:Set}(f:X->term label Y)j(o:term RadixRAMChild.label X):sub_term f(rename kids(RadixRAMChild.jumps j o))=jumps j(sub_term f(rename kids o)).
Proof. induction j;[reflexivity|cbn[RadixRAMChild.jumps jumps rename sub_term map];now rewrite IHj]. Qed.
Definition state {U:Set} t k(o:term label U):=equation(cstate(mem t)(word k))o.
Lemma children {U:Set} w rs t p k j(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists y d,W.path pos table(state t k(go(jumps j o)))d d(state t y o) /\length y=w /\number y=child(map RadixBackendIndexed.decoded rs)p j /\d<=(2*w+3)+j*(11*w+17).
Proof. intros M U0 L N Lim;destruct(@RadixRAMChild.child_address unit w rs t p k j(var tt)M U0 L N Lim)as[y[d[P[Len[V C]]]]];
 pose proof(@W.transferred _ _ _ _ kids(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun s=>signR(RadixRAMStatements.child_l s))child_table _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state RadixRAMChild.at_child graft place rename sub_graph sub_term map]in Run;rewrite !mem_child,!word_child,wire_jumps in Run;exists y,d;auto. Qed.
Lemma ends2 {U:Set} w rs t k(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length k=w->
 exists y d,W.path pos table(state t k(jump(jump o)))d d(state t y o) /\length y=w /\number y=ends(map RadixBackendIndexed.decoded rs)(ends(map RadixBackendIndexed.decoded rs)(number k)) /\d<=2*(11*w+17).
Proof. intros M U0 L;destruct(@RadixRAMChild.iterate_ends unit w rs t M U0 2 k(var tt)L)as[y[d[P[Len[V C]]]]];pose proof(@W.transferred _ _ _ _ kids(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun s=>signR(RadixRAMStatements.child_l s))child_table _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state RadixRAMChild.jumps graft place rename sub_graph sub_term map]in Run;rewrite !mem_child,!word_child in Run;exists y,d;auto. Qed.
Lemma read {U:Set} w rs t k s a e(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length k=w->nth_error rs(number k)=Some(s,a,e)->
 exists d,W.path pos table(equation(mem t)(mm RadixRAMTrie.Read[word k;o]))d d(equation(mm RadixRAMTrie.Reply[mem t;value(s,a,e)])o) /\ d<=7*w+8.
Proof. intros M U0 Len At;destruct(@RadixRAMChild.read_at unit w k t rs(var tt)M U0 Len)as[d[P Bound]];rewrite At,child_value in P;
 pose proof(@W.transferred _ _ _ _ kids(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun s=>signR(RadixRAMStatements.child_l s))child_table _ _ _ _ P)as Run.
 change(W.path pos table(equation(sub_term(fun _:unit=>o)(rename kids(RadixRAMChild.store t)))(mm RadixRAMTrie.Read[sub_term(fun _:unit=>o)(rename kids(RadixRAMChild.word k));o]))d d
 (equation(mm RadixRAMTrie.Reply[sub_term(fun _:unit=>o)(rename kids(RadixRAMChild.store t));mm(RadixRAMTrie.Value s)[sub_term(fun _:unit=>o)(rename kids(RadixRAMChild.word a));sub_term(fun _:unit=>o)(rename kids(RadixRAMChild.word e))]])o))in Run;rewrite !word_child,!mem_child in Run;exists d;auto. Qed.
Definition record {U:Set} s t k a e(o:term label U):=equation(cmd(Record s)[mem t;word k;word a;word e])o.
Lemma inspect_row {U:Set} w rs t k s a e(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length k=w->nth_error rs(number k)=Some(s,a,e)->
 exists d,W.path pos table(inspect(mem t)(word k)o)d d(record(classify s)t k a e o) /\d<=9*w+12.
Proof. intros M U0 Len At;destruct(@read U w rs t k s a e(cmd Got[word k;o])M U0 Len At)as[d[Run C]];
 exists((1+2*length k)+(1+(d+(1+1))));split;[eapply W.link;[apply duplicate|];step1;eapply W.link;[exact Run|];step1;fire|lia]. Qed.
Lemma select {U:Set} w rs t n id(o:term label U):RadixRAMBuild.registered w rs t->Forall(RadixBackendIndexed.uniform w)rs->length n=w->length id=w->number id<number n->
 exists q d,W.path pos table(choose(mem t)(word n)(word id)o)d d(equation(raw(RadixRAMStatements.New RadixRAMStatements.Found)[mem t;word n;word id;word q])o) /\length q=w /\number q=RAMDeclarations.statement_address(map RadixBackendIndexed.decoded rs)0(number n)(number id) /\d<=27*w+41.
Proof. intros M U0 Len Ilt Less;destruct(@RadixRAMStatements.declaration unit w rs t n id(var tt)M U0 Len Ilt)as[[q|][d[P[Ans C]]]];[|lia];destruct Ans as[Size[N Val]];
 pose proof(@W.transferred _ _ _ _ right(fun _:unit=>o)RadixRAMStatements.pos pos RadixRAMStatements.table table signR raw_table _ _ _ _ P)as Run.
 cbn[RadixRAMStatements.choose RadixRAMStatements.response RadixRAMStatements.found graft place rename sub_graph sub_term map]in Run;rewrite !word_statement,!mem_statement in Run;exists q,d;auto. Qed.
Print Assumptions children.
Print Assumptions inspect_row.
Print Assumptions select.
