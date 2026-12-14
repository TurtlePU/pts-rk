From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests ParallelJudgments.
From PTSrk.ExplicitPTS.research Require RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive location:Set:=C0|C1|C2|C3|C20|C30.
Definition offset l:=match l with C0=>0|C1=>1|C2|C20=>2|_=>3 end.
Definition down l:=match l with C20|C30=>true|_=>false end.
Definition address xs p l:=let x:=child xs p(offset l)in if down l then S x else x.
Inductive kind:Set:=Lambda|Application|Cast|Declaration|Shared|Other.
Definition classify t:=match t with eLam=>Lambda|eApp=>Application|eCast=>Cast|Framing.entry=>Declaration|eUse _=>Shared|_=>Other end.
Definition ops k:=match k with Lambda=>[C0;C2;C1]|Application=>[C2;C0;C1;C3;C0]
 |Cast=>[C1;C0;C20;C1;C30;C2;C3]|Declaration=>[C1;C2]|Shared=>[C0]|Other=>[]end.
Definition decode xs D k arg fields:=match k,fields with
 |Lambda,[a;b;c]=>[sort_test a;type_test b inline_field(single(raw_at c))]
 |Application,[a;b;c;d;e]=>[type_test a inline_field(virtual_product(raw_at b)(raw_at c));type_test d inline_field(single(raw_at e))]
 |Cast,[a;b;c;d;e;f;g]=>[sort_test a;type_test b inline_field(single(raw_at c));equality(erased_at d)(raw_at e);path_test f g]
 |Declaration,[a;b]=>[type_test a inline_field(single(raw_at b))]
 |Shared,[a]=>let u:=statement_pos D arg in if is_pi xs u then [type_test a(statement_field arg)(single(raw_at(child xs u 0)))] else [impossible]
 |_,_=>[]end.
Lemma fields_exact (rs:list I.entry) D p s a e:nth_error rs p=Some((s,a),e)->
 decode(map I.decoded rs)D(classify(S.F.tag_of s))(number a)(map(address(map I.decoded rs)p)(ops(classify(S.F.tag_of s))))=at_node(map I.decoded rs)D p.
Proof. intro H;unfold at_node,tag_at;rewrite (nth_error_map I.decoded p rs),H;cbn[I.decoded option_map Framing.code fst snd];unfold S.scope_tag;cbn[fst snd].
 destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.

Inductive control:Set:=Inspect|InspectCopied|InspectRead|Identify|Begin(k:kind)|ScheduleNil|ScheduleCons(l:location)|Each
 |Launch(l:location)|Collected|Prepend|Packed|FieldsNil|FieldsCons|Final|Close(k:kind)|Facts(k:kind).
Inductive label:Set:=Old(s:RadixRAMChild.label)|New(c:control).
Definition child_l s:=Old(RadixRAMChild.New s).
Definition tr s:=Old(RadixRAMChild.tr s).
Definition row s:=Old(RadixRAMChild.row s).
Definition pos k:=match k with Old s=>RadixRAMChild.pos s|New ScheduleNil|New(ScheduleCons _)|New Packed|New FieldsNil|New FieldsCons|New(Facts _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMChild.aux s|New Inspect|New(ScheduleCons _)=>1|New ScheduleNil|New FieldsNil=>0
 |New Identify|New Each|New(Launch _)|New Collected|New(Facts _)=>3|New(Begin _)=>4|_=>2 end.
Definition word {A:Set} k:=rename Old(@RadixRAMChild.word A k).
Definition store {A:Set} t:=rename Old(@RadixRAMChild.store A t).
Definition val {A:Set} r:=rename Old(@RadixRAMChild.val A r).
Definition state {A:Set} t k(o:term label A):=equation(node(child_l RadixRAMChild.State)[t;k])o.
Fixpoint schedule {A:Set} xs:term label A:=match xs with []=>node(New ScheduleNil)[]|l::ls=>node(New(ScheduleCons l))[schedule ls]end.
Fixpoint fields {A:Set} xs:term label A:=match xs with []=>node(New FieldsNil)[]|b::bs=>node(New FieldsCons)[word b;fields bs]end.
Fixpoint ends_of {A:Set} j(o:term label A):=match j with 0=>o|S i=>node(child_l(RadixRAMChild.Do RadixRAMChild.ExclusiveEnd))[ends_of i o]end.
Definition program {A:Set} l(o:term label A):=node(child_l(RadixRAMChild.Do RadixRAMChild.Successor))
 [ends_of(offset l)(if down l then node(child_l(RadixRAMChild.Do RadixRAMChild.Successor))[o]else o)].
Definition each {A:Set} ls t k(o:term label A):=equation ls(node(New Each)[t;k;o]).
Definition packed {A:Set} t fs(o:term label A):=equation(node(New Packed)[t;fs])o.
Definition new_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Inspect,Old(RadixRAMChild.New RadixRAMChild.State)=>Some(equation(v 1)(node(row Rows.Copy)[node(New InspectCopied)[v 0;v 2]]))
 |InspectCopied,Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))=>
   Some(equation(v 2)(node(tr RadixRAMTrie.Read)[v 0;node(New InspectRead)[v 1;v 3]]))
 |InspectRead,Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))=>
   Some(equation(v 1)(node(New Identify)[v 0;v 2;v 3]))
 |Identify,Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))=>
   Some(equation(v 1)(node(child_l RadixRAMChild.Discard)[node(New(Begin(classify(S.F.tag_of s))))[v 2;v 3;v 0;v 4]]))
 |Begin k,Old(RadixRAMChild.New RadixRAMChild.Gone)=>Some(each(schedule(ops k))(v 0)(v 1)(node(New(Close k))[v 2;v 3]))
 |Each,New ScheduleNil=>Some(equation(v 1)(node(child_l RadixRAMChild.Discard)[node(New Final)[v 0;v 2]]))
 |Each,New(ScheduleCons l)=>Some(equation(v 2)(node(row Rows.Copy)[node(New(Launch l))[v 0;v 1;v 3]]))
 |Launch l,Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))=>
   Some(state(v 3)(v 0)(program l(node(New Collected)[v 1;v 2;v 4])))
 |Collected,Old(RadixRAMChild.New RadixRAMChild.State)=>Some(each(v 3)(v 0)(v 2)(node(New Prepend)[v 1;v 4]))
 |Prepend,New Packed=>Some(packed(v 0)(node(New FieldsCons)[v 2;v 1])(v 3))
 |Final,Old(RadixRAMChild.New RadixRAMChild.Gone)=>Some(packed(v 0)(node(New FieldsNil)[])(v 1))
 |Close k,New Packed=>Some(equation(node(New(Facts k))[v 0;v 2;v 1])(v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMChild.table q s)|_=>None end|New c=>new_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMChild.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match new_rules p c with None=>true|Some g=>
 pos p && negb(pos(New c)) && conserved(free_names g)(seq 0(aux p+aux(New c))) &&bound_ok g && graph_arity aux g &&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with |x:RadixRAMChild.label|-_=>destruct x|x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x
 |x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x|x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x
 |x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x|x:control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x
 |x:RadixRAMChild.control|-_=>destruct x|x:location|-_=>destruct x|x:kind|-_=>destruct x end;try reflexivity.
 all: try solve[destruct(classify(S.F.tag_of id));reflexivity].
Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMChild.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   pose proof(embedded Old RadixRAMChild.pos pos RadixRAMChild.aux aux RadixRAMChild.table 12 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMChild.signature R0)as H;
   destruct H as[P[N[F[G[A C]]]]];repeat split;auto;lia.
 - change(new_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMChild.word A k))=word k.
Proof. unfold word,RadixRAMChild.word,RadixRAMBuild.word;induction k;cbn [stream datum rename sub_term map];rewrite ?IHk;reflexivity. Qed.
Lemma val_view {A:Set} s a e:@val A(Some(s,a,e))=node(tr(RadixRAMTrie.Value s))[word a;word e].
Proof. unfold val,RadixRAMChild.val;rewrite RadixRAMBuild.val_view;reflexivity. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename Old(@RadixRAMChild.val A r))=val r.
Proof. destruct r as[[[s a]e]|];[unfold RadixRAMChild.val;rewrite RadixRAMBuild.val_view,val_view;cbn[rename sub_term map];change(node(tr(RadixRAMTrie.Value s))
 [sub_term f(rename Old(RadixRAMChild.word a));sub_term f(rename Old(RadixRAMChild.word e))]=node(tr(RadixRAMTrie.Value s))[word a;word e]);rewrite !sub_word|];reflexivity. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMChild.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(RadixRAMChild.tr RadixRAMTrie.Tip)[RadixRAMChild.val(Some(s,a,e))]))=
    rename Old(node(RadixRAMChild.tr RadixRAMTrie.Tip)[RadixRAMChild.val(Some(s,a,e))]));cbn[rename sub_term map];rewrite sub_val;reflexivity.
 - change(sub_term f(rename Old(node(RadixRAMChild.tr RadixRAMTrie.Pair)[RadixRAMChild.store l;RadixRAMChild.store r]))=
    rename Old(node(RadixRAMChild.tr RadixRAMTrie.Pair)[RadixRAMChild.store l;RadixRAMChild.store r]));cbn[rename sub_term map];now rewrite L,R'.
Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)
 (equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMChild.copy unit k(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma erase {A:Set} bs(o:term label A):W.path pos table(equation(word bs)(node(child_l RadixRAMChild.Discard)[o]))(1+length bs)(1+length bs)
 (equation(node(child_l RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMChild.erase unit bs(var tt))as P;
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word in Run. Qed.
Lemma read_at {A:Set} w k t rs(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 exists d,W.path pos table(equation(store t)(node(tr RadixRAMTrie.Read)[word k;o]))d d
 (equation(node(tr RadixRAMTrie.Reply)[store t;val(nth_error rs(number k))])o)/\d<=7*w+8.
Proof. intros M U L;destruct(@RadixRAMChild.read_at unit w k t rs(var tt) M U L)as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word,!sub_store,sub_val in Run. Qed.
Lemma increment_path {A:Set} t k(o:term label A):exists d,W.path pos table(state(store t)(word k)(node(child_l(RadixRAMChild.Do RadixRAMChild.Successor))[o]))d d(state(store t)(word(increment k))o)/\d<=2*length k+3.
Proof. destruct(@RadixRAMChild.inc_path unit (RadixRAMChild.store t) k(var tt))as[d[P C]];exists d;split;[|assumption].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state graft place rename sub_graph sub_term map]in Run;now rewrite !sub_word,!sub_store in Run. Qed.
Lemma jump_sub {A:Set} j(o:term label A):sub_term (fun _:unit=>o)(rename Old(RadixRAMChild.jumps j (var tt)))=ends_of j o.
Proof. induction j;cbn[RadixRAMChild.jumps ends_of sub_term rename map];now rewrite ?IHj. Qed.
Lemma field {A:Set} w rs t p k l(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists y d,W.path pos table(state(store t)(word k)(program l o))d d(state(store t)(word y)o)/\
 number y=address(map I.decoded rs)p l/\d<=40*w+64.
Proof.
 intros M U L V Bound;set(rest:=if down l then node(child_l(RadixRAMChild.Do RadixRAMChild.Successor))[o]else o).
 destruct(@RadixRAMChild.child_address unit w rs t p k(offset l)(var tt) M U L V Bound)as[y[d[P[Len[N C]]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>rest)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state RadixRAMChild.at_child graft place rename sub_graph sub_term map]in Run;rewrite !sub_word,!sub_store,jump_sub in Run.
 assert(O:offset l<=3)by(destruct l;cbn[offset];lia).
 unfold program,address;fold rest;unfold rest in Run|-*;destruct(down l)eqn:Down.
 - destruct(@increment_path A t y o)as[a[Next Cost]];exists(increment y),(d+a);split;[eapply W.link;eassumption|split;[now rewrite increment_value,N|nia]].
 - exists y,d;split;[exact Run|split;[exact N|nia]].
Qed.
Theorem all_fields {A:Set} w rs t p k ls(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->
 exists ws d,W.path pos table(each(schedule ls)(store t)(word k)o)d d(packed(store t)(fields ws)o)/\
 map number ws=map(address(map I.decoded rs)p)ls/\d<=length ls*(42*w+69)+w+3.
Proof.
 intros M U L V Bound;revert o;induction ls as[|l ls IH];intro o.
 - exists[],(1+((1+length k)+1));split;[|split;[reflexivity|cbn[length Nat.mul];lia]].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - destruct(@field A w rs t p k l(node(New Collected)[word k;schedule ls;o]) M U L V Bound)as[y[d[P[N C]]]].
   destruct(IH(node(New Prepend)[word y;o]))as[ys[a[Q[Es Cost]]]];exists(y::ys),(1+((1+2*length k)+(1+(d+(1+(a+1))))));split.
   + eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link with(h:=state(store t)(word k)(program l(node(New Collected)[word k;schedule ls;o])));[apply W.one,W.firing;destruct l;reflexivity|].
     eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|apply W.one,W.firing;reflexivity].
   + split;[cbn[map];now rewrite N,Es|cbn[length Nat.mul];lia].
Qed.
Lemma begin_step {A:Set} h(t k a o:term label A):W.path pos table(equation(node(child_l RadixRAMChild.Gone)[])(node(New(Begin h))[t;k;a;o]))1 1
 (each(schedule(ops h))t k(node(New(Close h))[a;o])).
Proof. apply W.one,W.firing;destruct h;reflexivity. Qed.
Definition facts {A:Set} k t a bs(o:term label A):=equation(node(New(Facts k))[store t;word a;fields bs])o.
Theorem site {A:Set} w rs t k s a e(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->
 nth_error rs(number k)=Some((s,a),e)->length rs<2^w->
 exists ws d,W.path pos table(state(store t)(word k)(node(New Inspect)[o]))d d(facts(classify(S.F.tag_of s))t a ws o)/\
 (forall D,decode(map I.decoded rs)D(classify(S.F.tag_of s))(number a)(map number ws)=at_node(map I.decoded rs)D(number k))/\d<=310*w+510.
Proof.
 intros M U L At Bound;assert(Po:number k<length rs)by(apply nth_error_Some;congruence).
 pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ At))as[La Le];cbn in La,Le.
 set(h:=classify(S.F.tag_of s));destruct(@all_fields A w rs t (number k) k(ops h)(node(New(Close h))[word a;o]) M U L eq_refl ltac:(lia))as[ws[f[Do[Fs Cost]]]].
 destruct(@read_at A w k t rs(node(New InspectRead)[word k;o]) M U L)as[d[Read C]];rewrite At,val_view in Read.
 exists ws,(1+((1+2*length k)+(1+(d+(1+(1+((1+length e)+(1+(f+1)))))))));split.
 - eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Read|].
   do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);eapply W.link;[apply erase|];eapply W.link;[apply begin_step|].
   eapply W.link;[exact Do|apply W.one,W.firing;reflexivity].
 - split;[intro D;rewrite Fs;exact(@fields_exact rs D(number k)s a e At)|].
   assert(P:length(ops h)<=7)by(destruct h;cbn;lia);nia.
Qed.
Definition locations:=[C0;C1;C2;C3;C20;C30].
Definition kinds:=[Lambda;Application;Cast;Declaration;Shared;Other].
Definition controls:=[Inspect;InspectCopied;InspectRead;Identify;ScheduleNil;Each;Collected;Prepend;Packed;FieldsNil;FieldsCons;Final]++
 flat_map(fun l=>[ScheduleCons l;Launch l])locations++flat_map(fun k=>[Begin k;Close k;Facts k])kinds.
Definition labels:=map Old RadixRAMChild.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMChild.finite_signature|right;apply in_map];
 destruct c;try destruct l;try destruct k;cbn;tauto. Qed.
Print Assumptions site.
Print Assumptions fields_exact.
Print Assumptions finite_signature.
Print Assumptions signature.
