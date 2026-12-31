From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout.
From PTSrk.ExplicitPTS.research Require RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive comparison:Set:=Never|Always|Argument.
Definition parameterized t:=match t with rSort _|rVar _|rGlobal _|eSort _|eVar _|eGlobal _|eUse _|Framing.step _=>true|_=>false end.
Definition shape_test s t:=if opcode(S.F.tag_of s)=?opcode(S.F.tag_of t) then if parameterized(S.F.tag_of s)then Argument else Always else Never.
Definition decide_test mode eq:=match mode with Never=>false|Always=>true|Argument=>eq end.
Definition tag_test (a b:I.entry):=let '(s,x,_):=a in let '(t,y,_):=b in decide_test(shape_test s t)(number x=?number y).
Lemma tag_test_exact a b:tag_test a b=true<->Framing.code(I.decoded a)=Framing.code(I.decoded b).
Proof. destruct a as[[s x]e],b as[[t y]f];cbn[tag_test I.decoded Framing.code fst snd];unfold S.scope_tag,shape_test;cbn[fst snd].
 destruct(S.F.tag_of s),(S.F.tag_of t);cbn[opcode Nat.eqb parameterized decide_test load_arg];try destruct(number x=?0);try destruct(number y=?0);
 try easy;rewrite Nat.eqb_eq;split;congruence. Qed.

Inductive control:Set:=Loop|Run|FenceL|TestL|FenceR(l:bool)|TestR(l:bool)|LCopy|BorrowL|DataL|LEnd(s:R.small)|RCopy(s:R.small)
 |BorrowR(s:R.small)|DataR(s:R.small)|REnd(m:comparison)|Chose(m:comparison)|Taken(b:bool)|IncL|IncR
 |Bit(b:bool)|Trash|Resume(b:bool)|BoundsL|SavedL|BoundsR|SavedR.
Inductive label:Set:=Old(s:RadixRAMLocal.label)|New(c:control).
Definition core s:=Old(RadixRAMLocal.Old s).
Definition child_l s:=core(RadixRAMChild.New s).
Definition tr s:=core(RadixRAMChild.tr s).
Definition row s:=core(RadixRAMChild.row s).
Definition num s:=core(RadixRAMChild.num s).
Definition pos k:=match k with Old s=>RadixRAMLocal.pos s|New Loop|New(Bit _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMLocal.aux s|New Run|New(Bit _)=>1|New Trash|New(Resume _)=>2
 |New BoundsL|New SavedL=>3|New BoundsR|New SavedR=>4|New(REnd _)=>8|New(LEnd _)|New(DataR _)=>7|New DataL|New(RCopy _)|New(BorrowR _)|New(Chose _)|New(Taken _)=>6|_=>5 end.
Definition word {A:Set} k:=rename core(@RadixRAMChild.word A k).
Definition store {A:Set} t:=rename core(@RadixRAMChild.store A t).
Definition val {A:Set} r:=rename core(@RadixRAMChild.val A r).
Definition loop {A:Set} t p ep q eq(o:term label A):=equation(node(New Loop)[t;p;ep;q;eq])(node(New Run)[o]).
Fixpoint trash {A:Set} (xs:list(term label A))(o:term label A):=match xs with []=>o|x::ys=>node(New Trash)[x;trash ys o]end.
Definition result {A:Set} b t(o:term label A):=equation(node(New(Bit b))[t])o.
Definition close {A:Set} b t p ep q eq(o:term label A):=result b t(trash[p;ep;q;eq]o).
Definition reading {A:Set} t p ep q eq(o:term label A):=equation p(node(row Rows.Copy)[node(New LCopy)[t;ep;q;eq;o]]).
Definition advance {A:Set} t p ep q eq(o:term label A):=equation p(node(num Bits.Inc)[node(New IncL)[t;ep;q;eq;o]]).
Definition initial {A:Set} (l r:bool) t p ep q eq(o:term label A):=if l||r then close(l&&r)t p ep q eq o else reading t p ep q eq o.
Definition after {A:Set} (matched:bool) t p ep q eq(o:term label A):=if matched then advance t p ep q eq o else close false t p ep q eq o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Run,New Loop=>Some(equation (v 2)(node(row Rows.Copy)[node(New FenceL)[(v 0);(v 1);(v 3);(v 4);(v 5)]]))
 |FenceL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation (v 3)(node(num(Bits.EQ true))[(v 0);node(New TestL)[(v 2);(v 1);(v 4);(v 5);(v 6)]]))
 |TestL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return l))))))))))))=>Some(equation (v 4)(node(row Rows.Copy)[node(New(FenceR l))[(v 1);(v 0);(v 2);(v 3);(v 5)]]))
 |FenceR l,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation (v 5)(node(num(Bits.EQ true))[(v 0);node(New(TestR l))[(v 2);(v 3);(v 4);(v 1);(v 6)]]))
 |TestR l,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return r))))))))))))=>Some(initial l r (v 1) (v 2) (v 3) (v 0) (v 4) (v 5))
 |LCopy,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation (v 2)(node(tr RadixRAMTrie.Read)[(v 0);node(New BorrowL)[(v 1);(v 3);(v 4);(v 5);(v 6)]]))
 |BorrowL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))))=>Some(equation (v 1)(node(New DataL)[(v 0);(v 2);(v 3);(v 4);(v 5);(v 6)]))
 |DataL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s)))))=>Some(equation (v 1)(node(child_l RadixRAMChild.Discard)[node(New(LEnd s))[(v 0);(v 2);(v 3);(v 4);(v 5);(v 6);(v 7)]]))
 |LEnd s,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))=>Some(equation (v 4)(node(row Rows.Copy)[node(New(RCopy s))[(v 0);(v 1);(v 2);(v 3);(v 5);(v 6)]]))
 |RCopy s,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation (v 3)(node(tr RadixRAMTrie.Read)[(v 0);node(New(BorrowR s))[(v 2);(v 4);(v 5);(v 1);(v 6);(v 7)]]))
 |BorrowR s,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply))))=>Some(equation (v 1)(node(New(DataR s))[(v 2);(v 0);(v 3);(v 4);(v 5);(v 6);(v 7)]))
 |DataR s,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value u)))))=>Some(equation (v 1)(node(child_l RadixRAMChild.Discard)[node(New(REnd(shape_test s u)))[(v 2);(v 0);(v 3);(v 4);(v 5);(v 6);(v 7);(v 8)]]))
 |REnd m,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))=>Some(equation (v 0)(node(num(Bits.EQ true))[(v 1);node(New(Chose m))[(v 2);(v 3);(v 4);(v 5);(v 6);(v 7)]]))
 |Chose m,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return b))))))))))))=>Some(equation (v 0)(node(child_l RadixRAMChild.Discard)[node(New(Taken(decide_test m b)))[(v 1);(v 2);(v 3);(v 4);(v 5);(v 6)]]))
 |Taken b,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))=>Some(after b (v 0) (v 1) (v 2) (v 3) (v 4) (v 5))
 |IncL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))=>Some(equation (v 3)(node(num Bits.Inc)[node(New IncR)[(v 1);(v 0);(v 2);(v 4);(v 5)]]))
 |IncR,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true))))))))))))=>Some(loop (v 1) (v 2) (v 3) (v 0) (v 4) (v 5))
 |Trash,New(Bit b)=>Some(equation (v 1)(node(child_l RadixRAMChild.Discard)[node(New(Resume b))[(v 0);(v 2)]]))
 |Resume b,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone))=>Some(result b (v 0) (v 1))
 |BoundsL,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation(node(child_l RadixRAMChild.State)[(v 2);(v 0)])(node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[node(New SavedL)[(v 1);(v 3);(v 4)]]))
 |SavedL,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State))=>Some(equation(v 3)(node(row Rows.Copy)[node(New BoundsR)[v 0;v 2;v 1;v 4]]))
 |BoundsR,Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))=>Some(equation(node(child_l RadixRAMChild.State)[(v 2);(v 0)])(node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[node(New SavedR)[(v 3);(v 4);(v 1);(v 5)]]))
 |SavedR,Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State))=>Some(loop(v 0)(v 2)(v 3)(v 4)(v 1)(v 5))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMLocal.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMLocal.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p && negb(pos(New c)) && conserved(free_names g)(seq 0(aux p+aux(New c))) &&bound_ok g && graph_arity aux g &&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x|x:control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x
 |x:RadixRAMChild.control|-_=>destruct x|x:Bits.op|-_=>destruct x end;try reflexivity.
 all:repeat match goal with b:bool|-_=>destruct b|m:comparison|-_=>destruct m end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMLocal.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   pose proof(embedded Old RadixRAMLocal.pos pos RadixRAMLocal.aux aux RadixRAMLocal.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMLocal.signature R0)as H;
   destruct H as[P[N[F[G[A C]]]]];repeat split;auto;lia.
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.

Lemma child_rules p n:table(core p)(core n)=option_map(place core)(RadixRAMChild.table p n).
Proof. unfold core;rewrite inherited,RadixRAMLocal.inherited;destruct(RadixRAMChild.table p n);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename core(@RadixRAMChild.word A k))=word k.
Proof. unfold word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma val_view {A:Set} s a e:@val A(Some(s,a,e))=node(tr(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val,RadixRAMChild.val;rewrite RadixRAMBuild.val_view;reflexivity. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename core(@RadixRAMChild.val A r))=val r.
Proof. destruct r as[[[s a]e]|];[unfold RadixRAMChild.val;rewrite RadixRAMBuild.val_view,val_view;cbn[rename sub_term map];change(node(tr(RadixRAMTrie.Value s))
 [sub_term f(rename core(RadixRAMChild.word a));sub_term f(rename core(RadixRAMChild.word e))]=node(tr(RadixRAMTrie.Value s))[word a;word e]);rewrite !sub_word|];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename core(@RadixRAMChild.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename core(node(RadixRAMChild.tr RadixRAMTrie.Tip)[RadixRAMChild.val(Some(s,a,e))]))=
    rename core(node(RadixRAMChild.tr RadixRAMTrie.Tip)[RadixRAMChild.val(Some(s,a,e))]));cbn[rename sub_term map];rewrite sub_val;reflexivity.
 - change(sub_term f(rename core(node(RadixRAMChild.tr RadixRAMTrie.Pair)[RadixRAMChild.store l;RadixRAMChild.store r]))=
    rename core(node(RadixRAMChild.tr RadixRAMTrie.Pair)[RadixRAMChild.store l;RadixRAMChild.store r]));cbn[rename sub_term map];now rewrite L,R'.
Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMChild.copy unit k(var tt))as P;
 pose proof(@W.transferred _ _ _ _ core(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(child_l RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)
 (equation(node(child_l RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMChild.erase unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ core(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMChild.read_at unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ core(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word,!sub_store,sub_val in Run. Qed.
Lemma increment_word {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMChild.next unit k(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ core(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Definition frame s:=core(RadixRAMChild.Old(RadixRAMBuild.esc(S.Old s))).
Lemma frame_rules x y:table(frame x)(frame y)=option_map(place frame)(S.F.table x y).
Proof. unfold frame;rewrite child_rules,RadixRAMChild.inherited,RadixRAMBuild.scope_rules,S.inherited;destruct(S.F.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma frame_word {A D:Set} k(f:A->term label D):sub_term f(rename frame(@S.F.bitword A k))=word k.
Proof. unfold S.F.bitword,word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma equal_words {A:Set} p q(o:term label A):exists d,W.path pos table(equation(word p)(node(num(Bits.EQ true))[word q;o]))d d
 (equation(node(num(Bits.Return(number p=?number q)))[word p])o)/\d<=3*length p+length q+2.
Proof. destruct(@S.F.equal_bit unit p q true(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ frame(fun _:unit=>o)S.F.pos pos S.F.table table(fun _=>eq_refl)frame_rules _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !frame_word in Run. Qed.
Lemma release {A:Set} b t bs(o:term label A):exists d,W.path pos table(result b t(trash(map (@word A)bs)o))d d(result b t o)/\d<=fold_right (fun k a=>length k+3+a) 0 bs.
Proof. induction bs as[|x xs IH];[exists 0;split;[constructor|cbn;lia]|].
 destruct IH as[d[P C]];exists(1+((1+length x)+(1+d)));split;[|cbn[fold_right];lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|exact P]. Qed.
Lemma close_path {A:Set} b t p ep q eq(o:term label A):exists d,W.path pos table(close b t(word p)(word ep)(word q)(word eq)o)d d(result b t o)/\d<=length p+length ep+length q+length eq+12.
Proof. destruct(@release A b t[p;ep;q;eq]o)as[d[P C]];exists d;split;[exact P|cbn[fold_right]in C;lia]. Qed.
Lemma guards {A:Set} t p ep q eq(o:term label A):exists d,W.path pos table(loop t(word p)(word ep)(word q)(word eq)o)d d
 (initial(number p=?number ep)(number q=?number eq)t(word p)(word ep)(word q)(word eq)o)/\
 d<=3*length p+3*length ep+3*length q+3*length eq+11.
Proof. set(l:=number p=?number ep);set(r:=number q=?number eq).
 destruct(@equal_words A p ep(node(New TestL)[t;word ep;word q;word eq;o]))as[a[P C]];fold l in P.
 destruct(@equal_words A q eq(node(New(TestR l))[t;word p;word ep;word eq;o]))as[b[Q K]];fold r in Q.
 exists(1+((1+2*length ep)+(1+(a+(1+((1+2*length eq)+(1+(b+1))))))));split;[|lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|].
 apply W.one,W.firing;destruct l,r;reflexivity. Qed.
Lemma advance_path {A:Set} t p ep q eq(o:term label A):exists d,W.path pos table(advance t(word p)ep(word q)eq o)d d
 (loop t(word(increment p))ep(word(increment q))eq o)/\d<=2*length p+2*length q+4.
Proof. destruct(@increment_word A p(node(New IncL)[t;ep;word q;eq;o]))as[a[P C]];
 destruct(@increment_word A q(node(New IncR)[t;word(increment p);ep;eq;o]))as[b[Q K]];
 exists(a+(1+(b+1)));split;[|lia];eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|apply W.one,W.firing;reflexivity]. Qed.
Lemma taking {A:Set} b(t p ep q eq o:term label A):W.path pos table(equation(node(child_l RadixRAMChild.Gone)[])(node(New(Taken b))[t;p;ep;q;eq;o]))1 1
 (after b t p ep q eq o).
Proof. apply W.one,W.firing;destruct b;reflexivity. Qed.
Lemma compare_pair {A:Set} w rs t p q l r(ep eq o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->length q=w->
 nth_error rs(number p)=Some l->nth_error rs(number q)=Some r->exists d,W.path pos table(reading(store t)(word p)ep(word q)eq o)d d
 (after(tag_test l r)(store t)(word p)ep(word q)eq o)/\d<=26*w+42.
Proof.
 intros M U P Q L R';destruct l as[[s a]le],r as[[u b]re];pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ L))as[La Le].
 pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ R'))as[Lb Re];cbn in La,Le,Lb,Re.
 destruct(@read_at A w p t rs(node(New BorrowL)[word p;ep;word q;eq;o]) M U P)as[d[Read Cost]];rewrite L,val_view in Read.
 destruct(@read_at A w q t rs(node(New(BorrowR s))[word a;word p;ep;word q;eq;o]) M U Q)as[f[Fetch Fare]];rewrite R',val_view in Fetch.
 set(m:=shape_test s u);destruct(@equal_words A a b(node(New(Chose m))[store t;word p;ep;word q;eq;o]))as[g[Cmp C]].
 exists((1+2*length p)+(1+(d+(1+(1+((1+length le)+(1+((1+2*length q)+(1+(f+(1+(1+((1+length re)+(1+(g+(1+((1+length a)+1)))))))))))))))));split;[|lia].
 eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Read|].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Fetch|].
 do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link;[exact Cmp|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply taking].
Qed.
Definition slice (rs:list I.entry) p ep:=map(fun r=>Framing.code(I.decoded r))(firstn(ep-p)(skipn p rs)).
Lemma slice_count rs p ep:p<=ep->ep<=length rs->length(slice rs p ep)=ep-p.
Proof. intros P E;unfold slice;rewrite length_map,length_firstn,length_skipn,Nat.min_l by lia;reflexivity. Qed.
Lemma skip_next {A:Type}(rs:list A):forall p r,nth_error rs p=Some r->skipn p rs=r::skipn(S p)rs.
Proof. induction rs as[|a rs IH];intros[|p]r H;try discriminate;[cbn in H|-*;congruence|apply IH,H]. Qed.
Lemma slice_next rs p ep r:p<ep->nth_error rs p=Some r->slice rs p ep=Framing.code(I.decoded r)::slice rs(S p)ep.
Proof. intros B N;unfold slice;replace(ep-p)with(S(ep-S p))by lia;rewrite (skip_next rs p N);reflexivity. Qed.
Lemma terminal_correct rs p ep q eq:p<=ep->ep<=length rs->q<=eq->eq<=length rs->
 (p=?ep)||(q=?eq)=true ->((p=?ep)&&(q=?eq)=true <->slice rs p ep=slice rs q eq).
Proof. intros P E Q F Done;assert(L:=@slice_count rs p ep P E);assert(R0:=@slice_count rs q eq Q F).
 destruct(Nat.eqb_spec p ep), (Nat.eqb_spec q eq);try discriminate;cbn.
 - destruct(slice rs p ep),(slice rs q eq);cbn in L,R0;try lia;tauto.
 - split;[discriminate|intro H;rewrite H in L;lia].
 - split;[discriminate|intro H;rewrite H in L;lia].
Qed.
Theorem compare_intervals {A:Set} w rs t(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall p ep q eq,length p=w->length ep=w->length q=w->length eq=w->
 number p<=number ep->number ep<=length rs->number q<=number eq->number eq<=length rs->
 exists b d,W.path pos table(loop(store t)(word p)(word ep)(word q)(word eq)o)d d(result b(store t)o)/\
 (b=true<->slice rs(number p)(number ep)=slice rs(number q)(number eq))/\d<=(number eq-number q+1)*(50*w+90).
Proof.
 intros M U Bound p ep q eq;remember(number eq-number q)as fuel eqn:F;revert p q F;induction fuel as[|fuel IH];intros p q F Lp LE Lq LF Lo Hi Lo' Hi'.
 all:destruct(@guards A(store t)p ep q eq o)as[a[G CG]].
 all:remember((number p=?number ep)||(number q=?number eq))as done eqn:D;destruct done.
 1,3: destruct(@close_path A ((number p=?number ep)&&(number q=?number eq))(store t)p ep q eq o)as[b[P C]];unfold initial in G;rewrite <-D in G;
 exists((number p=?number ep)&&(number q=?number eq)),(a+b);split;[eapply W.link;eassumption|split;[apply terminal_correct;auto|nia]].
 { symmetry in D;apply orb_false_iff in D as[_ D];apply Nat.eqb_neq in D;lia. }
 symmetry in D;pose proof D as D';apply orb_false_iff in D' as[D1 D2];apply Nat.eqb_neq in D1,D2;unfold initial in G;rewrite D in G.
 assert(S1:exists u,nth_error rs(number p)=Some u)by(destruct(nth_error rs(number p))eqn:N;[eauto|apply nth_error_None in N;lia]).
 assert(S2:exists u,nth_error rs(number q)=Some u)by(destruct(nth_error rs(number q))eqn:N;[eauto|apply nth_error_None in N;lia]).
 destruct S1 as[u R1],S2 as[v R2];destruct(@compare_pair A w rs t p q u v(word ep)(word eq)o M U Lp Lq R1 R2)as[b[C CC]].
 rewrite (@slice_next rs (number p)(number ep) u ltac:(lia) R1),(@slice_next rs (number q)(number eq) v ltac:(lia) R2);destruct(tag_test u v)eqn:Tb;cbn[after]in C.
 - apply tag_test_exact in Tb;destruct(@advance_path A(store t)p(word ep)q(word eq)o)as[j[J CJ]].
   assert(Li:forall k,length k=w->S(number k)<2^w->length(increment k)=w).
   { intros k K H;pose proof (RadixRAMBuild.inc_length k);assert(L:length(increment k)<=w)by(apply S.F.increment_fits;lia);lia. }
   destruct(IH(increment p)(increment q)ltac:(rewrite increment_value;lia)(Li p Lp ltac:(lia)) LE (Li q Lq ltac:(lia)) LF ltac:(rewrite increment_value;lia)Hi
     ltac:(rewrite increment_value;lia)Hi')as[yes[d[Run[E Cost]]]];rewrite !increment_value in E;rewrite ?increment_value in Cost.
   exists yes,(a+(b+(j+d)));split;[eapply W.link;[exact G|];eapply W.link;[exact C|];eapply W.link;eassumption|split;[rewrite E,Tb;split;congruence|]].
   replace(number eq-number q+1)with(S(number eq-S(number q)+1))by lia;cbn[Nat.mul];lia.
 - destruct(@close_path A false(store t)p ep q eq o)as[j[J CJ]];exists false,(a+(b+j));split;[eapply W.link;[exact G|];eapply W.link;eassumption|].
   split;[split;[discriminate|intro H;assert(A1:Framing.code(I.decoded u)=Framing.code(I.decoded v))by congruence;apply (proj2(tag_test_exact u v)) in A1;congruence]|nia].
Qed.
Lemma fetch_end {A:Set} w rs t k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(node(child_l RadixRAMChild.State)[store t;word k])(node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[o]))d d
 (equation(node(child_l RadixRAMChild.State)[store t;word(RadixRAMChild.end_word rs k)])o)/\d<=11*w+17.
Proof. intros M U L;destruct(@RadixRAMChild.end_path unit w rs t k(var tt) M U L)as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ core(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)child_rules _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word,!sub_store in Run. Qed.
Definition compare_at {A:Set} t p q(o:term label A):=equation p(node(row Rows.Copy)[node(New BoundsL)[t;q;o]]).
Lemma endpoints {A:Set} w rs t p q(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->length q=w->
 exists d,W.path pos table(compare_at(store t)(word p)(word q)o)d d
 (loop(store t)(word p)(word(RadixRAMChild.end_word rs p))(word q)(word(RadixRAMChild.end_word rs q))o)/\d<=26*w+40.
Proof. intros M U Lp Lq;destruct(@fetch_end A w rs t p(node(New SavedL)[word p;word q;o]) M U Lp)as[a[P C]].
 destruct(@fetch_end A w rs t q(node(New SavedR)[word p;word(RadixRAMChild.end_word rs p);word q;o]) M U Lq)as[b[Q K]].
 exists((1+2*length p)+(1+(a+(1+((1+2*length q)+(1+(b+1)))))));split;[|lia].
 eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact P|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];
 eapply W.link;[exact Q|apply W.one,W.firing;reflexivity]. Qed.
From PTSrk.ExplicitPTS Require RAMInput ClosedTarget.
Lemma spell_append x:forall t u,RAMInput.spell x(t++u)=RAMInput.spell x t++u.
Proof. induction x;intros;cbn [RAMInput.spell];now rewrite ?IHx4,?IHx3,?IHx2,?IHx1,?IHx. Qed.
Lemma slice_placed rs p x:placed(map I.decoded rs)p x->slice rs p(p+nodes x)=RAMInput.spell x[].
Proof. intros[z H];unfold slice;rewrite <-(map_map I.decoded Framing.code _),<-firstn_map,<-skipn_map,H,<-firstn_map,emitted_tags.
 replace(p+nodes x-p)with(nodes x)by lia;replace(RAMInput.spell x(map Framing.code z)) with (RAMInput.spell x[]++map Framing.code z) by (symmetry;exact(@spell_append x [] (map Framing.code z))).
 pose proof(spelled_length x [])as L;cbn[length]in L;replace(nodes x)with(length(RAMInput.spell x[]))by lia;now rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r. Qed.
Lemma raw_literal x y:RAMInput.spell(raw_node x)[]=RAMInput.spell(raw_node y)[]<->x=y.
Proof. split;[intro H|now intros ->];apply(f_equal(fold_right item_step(Some[])))in H.
 pose proof(read_raw x [])as L;pose proof(read_raw y [])as R;cbn[item_node]in L,R;rewrite L,R in H;cbn in H;congruence. Qed.
Theorem raw_comparison {A:Set} w rs t p q x y(o:term label A):
 RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->length q=w->
 placed(map I.decoded rs)(number p)(raw_node x)->placed(map I.decoded rs)(number q)(raw_node y)->
 exists b d,W.path pos table(compare_at(store t)(word p)(word q)o)d d(result b(store t)o)/\
 (b=true<->x=y)/\d<=(nodes(raw_node y)+1)*(76*w+130).
Proof.
 intros M U Bound P Q Pl Pr;pose proof(@located_end _ _ _ Pl)as EL;pose proof(@located_end _ _ _ Pr)as ER.
 pose proof(@located_size _ _ _ Pl)as LL;pose proof(@located_size _ _ _ Pr)as LR;rewrite length_map in LL,LR.
 pose proof(RadixRAMChild.end_exact rs p)as Le;pose proof(RadixRAMChild.end_exact rs q)as Re;rewrite EL in Le;rewrite ER in Re.
 destruct(@endpoints A w rs t p q o M U P Q)as[a[Start C]].
 destruct(@compare_intervals A w rs t o M U Bound p(RadixRAMChild.end_word rs p)q(RadixRAMChild.end_word rs q)P
   (@RadixRAMChild.end_width w rs p U P) Q (@RadixRAMChild.end_width w rs q U Q)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as[b[d[Run[Val Cost]]]].
 exists b,(a+d);split;[eapply W.link;eassumption|split;[rewrite Val,Le,Re,(@slice_placed rs _ _ Pl),(@slice_placed rs _ _ Pr);apply raw_literal|]].
 rewrite Re in Cost;replace(number q+nodes(raw_node y)-number q)with(nodes(raw_node y))in Cost by lia;nia.
Qed.
Definition controls:=[Loop;Run;FenceL;TestL;FenceR false;FenceR true;TestR false;TestR true;LCopy;BorrowL;DataL;IncL;IncR;Bit false;Bit true;Trash;
 Resume false;Resume true;Taken false;Taken true;BoundsL;SavedL;BoundsR;SavedR]++
 flat_map(fun s=>[LEnd s;RCopy s;BorrowR s;DataR s])R.smalls++flat_map(fun m=>[REnd m;Chose m])[Never;Always;Argument].
Definition labels:=map Old RadixRAMLocal.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMLocal.finite_signature|right;apply in_map];unfold controls;
 apply in_or_app;destruct c;try solve[left;try destruct l;try destruct b;cbn;tauto].
 all:right;apply in_or_app;try solve[left;apply in_flat_map;exists s;split;[apply R.all_small|cbn;tauto]];right;destruct m;cbn;tauto. Qed.
Print Assumptions compare_intervals.
Print Assumptions raw_comparison.
Print Assumptions signature.
Print Assumptions finite_signature.
