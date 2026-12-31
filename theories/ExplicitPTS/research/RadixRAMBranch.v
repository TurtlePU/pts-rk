From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout Intervals.
From PTSrk.ExplicitPTS.research Require RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition form s:=match S.F.tag_of s with rPi=>Some ClosedTarget.prod_tag|rLam=>Some ClosedTarget.lam_tag|rApp=>Some ClosedTarget.app_tag|_=>None end.
Inductive control:Set:=Save|Lookup|Data|DiscardEnd|Head(k:option ClosedTarget.op)|Atom|Leaf|Left(k:ClosedTarget.op)|Right(k:ClosedTarget.op)|Both(k:ClosedTarget.op)
 |Fork(k:ClosedTarget.op)|DropOrder|Kept(c:comparison)|Order(c:comparison).
Inductive label:Set:=Old(s:RadixRAMContract.label)|New(c:control).
Definition cur s:=Old(RadixRAMContract.cur s).
Definition ar s:=cur(RadixRAMCursor.Old s).
Definition row c:=Old(RadixRAMContract.row c).
Definition drop c:=Old(RadixRAMContract.drop c).
Definition gate c:=cur(RadixRAMCursor.tr c).
Definition num c:=cur(RadixRAMCursor.num c).
Definition alu c:=ar(RadixRAMArithmetic.New c).
Definition pos k:=match k with Old s=>RadixRAMContract.pos s|New Leaf|New(Fork _)|New(Order _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMContract.aux s|New Leaf|New DropOrder=>1
 |New Data|New(Head _)|New(Fork _)|New(Kept _)=>3|_=>2 end.
Definition word {A:Set} k:=rename Old(@RadixRAMContract.word A k).
Definition store {A:Set} t:=rename cur(@RadixRAMCursor.store A t).
Definition val {A:Set} r:=rename cur(@RadixRAMCursor.val A r).
Definition open_root {A:Set} m p(o:term label A):=equation p(node(row Rows.Copy)[node(New Save)[m;o]]).
Definition right_of {A:Set} m p(o:term label A):=equation(node(drop RadixRAMChild.State)[m;p])(node(drop(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[o]).
Definition decide {A:Set} k m p(o:term label A):=match k with None=>equation p(node(drop RadixRAMChild.Discard)[node(New Atom)[m;o]])
 |Some op=>equation p(node(num Bits.Inc)[node(New(Left op))[m;o]])end.
Definition ordered {A:Set} x y(o:term label A):=equation x(node(alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus false Eq))[y;node(New DropOrder)[o]]).
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Save,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))=>Some(equation (v 2)(node(gate RadixRAMTrie.Read)[(v 0);node(New Lookup)[(v 1);(v 3)]]))
 |Lookup,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))))))))=>Some(equation(v 1)(node(New Data)[(v 0);(v 2);(v 3)]))
 |Data,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[node(New DiscardEnd)[(v 1);node(New(Head(form s)))[(v 2);(v 3);(v 4)]]]))
 |DiscardEnd,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[(v 1)]))
 |Head k,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))=>Some(decide k (v 0) (v 1) (v 2))
 |Atom,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))=>Some(equation(node(New Leaf)[(v 0)])(v 1))
 |Left k,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.New(Bits.Return true)))))))))))))))))))))=>Some(equation(v 0)(node(row Rows.Copy)[node(New(Right k))[(v 1);(v 2)]]))
 |Right k,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))=>Some(right_of (v 2)(v 0)(node(New(Both k))[(v 1);(v 3)]))
 |Both k,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.State)))))))))))=>Some(equation(node(New(Fork k))[(v 0);(v 2);(v 1)])(v 3))
 |DropOrder,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.New(RadixRAMArithmetic.Returned _ ord))))))))=>Some(equation(v 0)(node(drop RadixRAMChild.Discard)[node(New(Kept ord))[(v 1);(v 2);(v 3)]]))
 |Kept ord,Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))=>Some(equation(node(New(Order ord))[(v 0);(v 1)])(v 2))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMContract.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMContract.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;try destruct k;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMContract.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMContract.pos pos RadixRAMContract.aux aux RadixRAMContract.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMContract.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.


Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMContract.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma ar_rules x y:table(ar x)(ar y)=option_map(place ar)(RadixRAMArithmetic.table x y).
Proof. unfold ar;rewrite cur_rules,RadixRAMCursor.inherited;destruct(RadixRAMArithmetic.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k := unfold word,RadixRAMContract.word,RadixRAMArithmetic.word,RadixRAMSubstitute.word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,RadixRAMChild.word,RadixRAMBuild.word;let IH:=fresh in induction k as[|a k IH];cbn [stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMContract.word A k))=word k. Proof. word_proof k. Qed.
Lemma cur_word {A D:Set} k(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.word A k))=word k. Proof. word_proof k. Qed.
Lemma ar_word {A D:Set} k(f:A->term label D):sub_term f(rename ar(@RadixRAMArithmetic.word A k))=word k. Proof. word_proof k. Qed.
Lemma lift_cur_word {A:Set} k:rename cur(@RadixRAMCursor.word A k)=word k. Proof. word_proof k. Qed.
Lemma cur_value {A D:Set} r(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.val A r))=rename cur(@RadixRAMCursor.val D r).
Proof. destruct r as[[[s a]e]|];[rewrite !RadixRAMCursor.val_view;cbn[rename sub_term map];now rewrite !cur_word,!lift_cur_word|reflexivity]. Qed.
Lemma cur_store {A D:Set} t(f:A->term label D):sub_term f(rename cur(@RadixRAMCursor.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Tip)[RadixRAMCursor.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite cur_value.
 - change(sub_term f(rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]))=
    rename cur(node(RadixRAMCursor.tr RadixRAMTrie.Pair)[RadixRAMCursor.store l;RadixRAMCursor.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.

Local Ltac from_cur o P := let G:=fresh "G" in pose proof(@W.transferred _ _ _ _ cur(fun _:unit=>o)RadixRAMCursor.pos pos RadixRAMCursor.table table(fun _=>eq_refl)cur_rules _ _ _ _ P)as G;
 cbn[RadixRAMCursor.ens graft place rename sub_graph sub_term map]in G;rewrite ?cur_word,?cur_store,?cur_value in G;exact G.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMCursor.copy unit k(var tt))as P;from_cur o P. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(drop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMCursor.erase unit k(var tt))as P;from_cur o P. Qed.
Lemma inc {A:Set} k(o:term label A):exists d,W.path pos table(equation(word k)(node(num Bits.Inc)[o]))d d(equation(node(num(Bits.Return true))[word(increment k)])o)/\d<=2*length k+1.
Proof. destruct(@RadixRAMCursor.inc unit k(var tt))as[d[P C]];exists d;split;[from_cur o P|assumption]. Qed.
Lemma fetch_end {A:Set} w rs t k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(right_of(store t)(word k)o)d d(equation(node(drop RadixRAMChild.State)[store t;word(RadixRAMChild.end_word rs k)])o)/\d<=11*w+17.
Proof. intros M U L;destruct(@RadixRAMCursor.fetch_end unit w rs t k(var tt) M U L)as[d[P C]];exists d;split;[from_cur o P|assumption]. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(gate RadixRAMTrie.Read)[word k;o]))d d(equation(node(gate RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMCursor.read_at unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[from_cur o P|assumption]. Qed.
Lemma value_view {A:Set} s a e:@val A(Some(s,a,e))=node(gate(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val;rewrite RadixRAMCursor.val_view;cbn[rename map];now rewrite !lift_cur_word. Qed.
Definition shape (x:ClosedTarget.tree):=match x with ClosedTarget.node k _ _=>Some k|_=>None end.
Lemma form_read s a x:S.scope_tag(s,a)=top(raw_node x)->form s=shape x.
Proof. unfold S.scope_tag,form;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);
 destruct x;try destruct o;cbn;congruence. Qed.
Lemma reach {A:Set} w rs t p x(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->placed(map I.decoded rs)(number p)(raw_node x)->
 exists n,W.path pos table(open_root(store t)(word p)o)n n(decide(shape x)(store t)(word p)o)/\n<=11*w+17.
Proof. intros M U L Px;destruct(@RadixRAMPaths.row_head w rs(number p)(raw_node x)U Px)as[s[a[e[At[Tag[La Le]]]]]].
 destruct(@read_at A w p t rs(node(New Lookup)[word p;o]) M U L)as[n[Q C]];rewrite At,value_view in Q.
 exists((1+2*length p)+(1+(n+(1+(1+((1+length a)+(1+((1+length e)+1))))))));split;[|lia].
 eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|];do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];rewrite <-(@form_read s a x Tag);apply W.one,W.firing.
 change(Some(sub_graph(load(node(drop RadixRAMChild.Gone)[])[store t;word p;o])(decide(form s)(var 0)(var 1)(var 2)))=Some(decide(form s)(store t)(word p)o));unfold decide;destruct(form s);reflexivity. Qed.
Definition left_child p:=increment p.
Definition right_child rs p:=RadixRAMChild.end_word rs(left_child p).
Lemma children_fields w rs p k l r:Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(raw_node(ClosedTarget.node k l r))->
 let a:=left_child p in let b:=right_child rs p in length a=w/\length b=w/\number a=S(number p)/\number b=S(number p)+nodes(raw_node l)/\
 placed(map I.decoded rs)(number a)(raw_node l)/\placed(map I.decoded rs)(number b)(raw_node r).
Proof. intros U Size L Px a b;pose proof(@located_child _ _ _ 0(raw_node l) Px ltac:(destruct k;reflexivity))as PL;pose proof(@located_child _ _ _ 1(raw_node r) Px ltac:(destruct k;reflexivity))as PR.
 change(placed(map I.decoded rs)(S(number p))(raw_node l))in PL;change(placed(map I.decoded rs)(ends(map I.decoded rs)(S(number p)))(raw_node r))in PR.
 pose proof(@located_size _ _ _ PL)as Bound;rewrite length_map in Bound;assert(A:number a=S(number p))by apply increment_value;assert(Wa:length a=w)by(apply RadixRAMPaths.inc_width;lia).
 pose proof(@located_end _ _ _ PL)as E;assert(Bb:number b=ends(map I.decoded rs)(number a))by apply RadixRAMChild.end_exact;rewrite A in Bb.
 repeat split;auto;[apply RadixRAMChild.end_width;auto|lia|now rewrite A|now rewrite Bb]. Qed.
Definition opened {A:Set} rs t p x(o:term label A):=match shape x with None=>equation(node(New Leaf)[store t])o|Some k=>equation(node(New(Fork k))[store t;word(left_child p);word(right_child rs p)])o end.
Theorem raw_children {A:Set} w rs t p x(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)(raw_node x)->
 exists n,W.path pos table(open_root(store t)(word p)o)n n(opened rs t p x o)/\n<=27*w+43.
Proof. intros M U Size L Px;destruct(@reach A w rs t p x o M U L Px)as[n[P C]];destruct x as[z|z|z|k l r].
 1-3:exists(n+((1+length p)+1));split;[eapply W.link;[exact P|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity]|lia].
 destruct(@children_fields w rs p k l r U Size L Px)as[La _];destruct(@inc A p(node(New(Left k))[store t;o]))as[i[In C1]].
 destruct(@fetch_end A w rs t(left_child p)(node(New(Both k))[word(left_child p);o])M U La)as[j[J C2]].
 exists(n+(i+(1+((1+2*length(left_child p))+(1+(j+1))))));split;[|lia];eapply W.link;[exact P|];eapply W.link;[exact In|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact J|apply W.one,W.firing;reflexivity]. Qed.
Definition calc {A:Set} op x y(o:term label A):=equation x(node(alu(RadixRAMArithmetic.Calc op false Eq))[y;o]).
Definition returned {A:Set} b ord z x y(o:term label A):=equation(node(alu(RadixRAMArithmetic.Returned b ord))[z;x;y])o.
Lemma calculate {A:Set} op x y(o:term label A):length x=length y->let z:=RadixRAMArithmetic.arithmetic op x y false Eq in
 W.path pos table(calc op(word x)(word y)o)(3*length x+2)(3*length x+2)(returned(RadixRAMArithmetic.flags z)(RadixRAMArithmetic.ordering z)(word(RadixRAMArithmetic.digits z))(word x)(word y)o).
Proof. intros L z;pose proof(@RadixRAMArithmetic.execute unit op x y false Eq(var tt)L)as P;pose proof(@W.transferred _ _ _ _ ar(fun _:unit=>o)RadixRAMArithmetic.pos pos RadixRAMArithmetic.table table(fun _=>eq_refl)ar_rules _ _ _ _ P)as G;
 cbn[RadixRAMArithmetic.start RadixRAMArithmetic.ret graft place rename sub_graph sub_term map]in G;rewrite !ar_word in G;exact G. Qed.
Lemma compare_words {A:Set} x y(o:term label A):length x=length y->exists n,W.path pos table(ordered(word x)(word y)o)n n(equation(node(New(Order(number x?=number y)))[word x;word y])o)/\n<=4*length x+5.
Proof. intro L;set(z:=RadixRAMArithmetic.arithmetic RadixRAMArithmetic.Minus x y false Eq);pose proof(@RadixRAMArithmetic.arithmetic_exact RadixRAMArithmetic.Minus x y false Eq L)as[Len[Order Val]];fold z in Len,Order.
 assert(O:RadixRAMArithmetic.ordering z=(number x?=number y))by(rewrite Order;unfold RadixRAMArithmetic.terminal_order;destruct(number x?=number y);reflexivity).
 exists((3*length x+2)+(1+((1+length(RadixRAMArithmetic.digits z))+1)));split;[|lia];eapply W.link;[apply calculate;exact L|].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|];rewrite <-O;apply W.one,W.firing;reflexivity. Qed.
Definition ops:=[ClosedTarget.prod_tag;ClosedTarget.lam_tag;ClosedTarget.app_tag].
Definition controls:=[Save;Lookup;Data;DiscardEnd;Head None;Atom;Leaf;DropOrder]++flat_map(fun k=>[Head(Some k);Left k;Right k;Both k;Fork k])ops++
 flat_map(fun c=>[Kept c;Order c])[Eq;Lt;Gt].
Definition labels:=map Old RadixRAMContract.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMContract.finite_signature|right;apply in_map];destruct c;try destruct k;try destruct o;try destruct c;cbn;tauto. Qed.
Print Assumptions raw_children.
Print Assumptions compare_words.
Print Assumptions signature.
Print Assumptions finite_signature.
