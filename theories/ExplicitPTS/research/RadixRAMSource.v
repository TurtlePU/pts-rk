From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope RAMDeclarations RAMScopeLanes RAMAncestors FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings. Module L:=RadixRAMLocal. Module Br:=RadixRAMBranch.
Inductive descriptor:Set:=Absent|ZeroRank|Component|Local|Global|Product|Applied|Erased.
Record description(T:Type):=Desc{ shape:descriptor; first:T; second:T }.
Arguments Desc {_}.
Definition read_desc p(v:description(list bool)):=let x:=number(first v)in let y:=number(second v)in match shape v with Absent=>RecordRequests.missing
 |ZeroRank=>literal(single(known_rank 0))|Component=>component_rank p|Local=>weakened x(erased_at y)|Global=>weakened x(raw_at y)
 |Product=>literal(virtual_product(erased_at x)(raw_at y))|Applied=>applied(raw_at x)(erased_at y)|Erased=>literal(single(erased_at x))end.
Definition width w(v:description(list bool)):=length(first v)<=w/\length(second v)<=w/\
 match shape v with Local|Global|Product|Applied=>length(first v)=w/\length(second v)=w|Erased=>length(first v)=w|_=>True end.
Lemma width_bounds w v:width w v->length(first v)<=w/\length(second v)<=w. Proof. unfold width;tauto. Qed.
Definition address(f:Q.fact(list bool)):=match f with Q.Bound p _ _|Q.Foreign p _ _|Q.Plain _ p _|Q.Missing p=>p end.
Inductive template:=LambdaField|ApplyField|CastField|UseField.
Definition sites k:=match k with LambdaField=>[L.C0;L.C1]|ApplyField=>[L.C1;L.C3]|CastField=>[L.C1]|UseField=>[L.C0]end.
Definition locations k:=map L.offset(sites k).
Lemma direct_sites k:Forall P.Fields.direct(sites k).
Proof. destruct k;repeat constructor. Qed.
Inductive control:Set:=Route|Resume|Copy(k:template)|Packed(k:template)|First(k:template)|Skip(k:template)|Last(k:template)
 |ForGlobal|ForUse|ProductHead|Info(k:descriptor)|Selected.
Inductive label:Set:=Old(s:D.label)|New(c:control).
Definition loc s:=Old(D.Old(Q.bnd(Bnd.cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.Old s)))))).
Definition br s:=Old(D.Old(Q.bnd(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old s))))).
Definition hop c:=Old(D.hop c).
Definition row c:=Old(D.row c).
Definition word {A:Set} x:=rename Old(@D.word A x).
Definition store {A:Set} t:=rename Old(@D.store A t).
Definition fields {A:Set} ws:=rename loc(@L.fields A ws).
Definition schedule {A:Set} k:=rename loc(@L.schedule A(sites k)).
Definition facts {A:Set} fs:=rename Old(@D.facts A fs).
Definition one {A:Set}(f:Q.fact(list bool))(tail:term label A):=match f with Q.Plain k p a=>node(Old(D.Old(Q.New(Q.FPlain k))))[word p;word a;tail]
 |Q.Bound p a b=>node(Old(D.Old(Q.New Q.FBound)))[word p;word a;word b;tail]|Q.Foreign p a b=>node(Old(D.Old(Q.New Q.FGlobal)))[word p;word a;word b;tail]
 |Q.Missing p=>node(Old(D.Old(Q.New Q.FMissing)))[word p;tail]end.
Definition pos k:=match k with Old s=>D.pos s|New(Info _)|New Selected=>true|_=>false end.
Definition aux k:=match k with Old s=>D.aux s|New Resume|New(Info _)=>2|New Route=>3|New ForGlobal|New ForUse=>4
 |New(Last _)=>8|New(Skip _)=>7|New(First _)=>6|New Selected|New(Packed _)|New(Copy _)|New ProductHead=>5 end.
Definition task(A:Set):Type:=(term label A*term label A)%type.
Definition act {A:Set}(z:task A):=equation(fst z)(snd z).
Definition before {A:Set}(x:term label A)(z:task A):task A:=(x,node(hop RadixRAMChild.Discard)[node(New Resume)[fst z;snd z]]).
Definition value {A:Set} k x y:=@node label A(New(Info k))[x;y].
Definition selected {A:Set} k m c p x y tail(o:term label A):task A:=(node(New Selected)[m;c;p;value k x y;tail],o).
Definition emptyword {A:Set}:term label A:=word[].
Definition immediate {A:Set} k m c p tail(o:term label A):task A:=selected k m c p emptyword emptyword tail o.
Definition gather {A:Set} k m c p extra tail(o:term label A):task A:=(p,node(row Rows.Copy)[node(New(Copy k))[m;c;extra;tail;o]]).
Definition enter {A:Set} f m c(o:term label A):=equation f(node(New Route)[m;c;o]).
Definition statement {A:Set} m c id(o:term label A):task A:=(c,node(Old(D.alu(RadixRAMArithmetic.Calc RadixRAMArithmetic.Minus true Eq)))[id;node(Old(D.New D.Select))[m;o]]).
Definition opening {A:Set} m p(o:term label A):task A:=(p,node(row Rows.Copy)[node(br(Br.New Br.Save))[m;o]]).
Definition plain {A:Set} k p a tail m c(o:term label A):task A:=match k with P.Lambda=>gather LambdaField m c p a tail o
 |P.Apply=>gather ApplyField m c p a tail o|P.Cast=>gather CastField m c p a tail o|P.Use=>gather UseField m c p a tail o
 |P.Product=>before a(immediate Component m c p tail o)|P.Universe=>before a(immediate ZeroRank m c p tail o)
 | _=>before a(immediate Absent m c p tail o)end.
Definition each {A:Set} k m p(o:term label A):=equation(schedule k)(node(loc(L.New L.Each))[m;p;o]).
Definition singleton {A:Set} k a m c p extra tail(o:term label A):task A:=match k with
 |UseField=>statement m c extra(node(New ForUse)[p;a;tail;o])
 | _=>before extra(selected Erased m c p a emptyword tail o)end.
Definition pair {A:Set} k a b m c p extra tail(o:term label A):task A:=before extra(selected(match k with ApplyField=>Applied|_=>Product end)m c p a b tail o).
Definition disjoint {A:Set} op m l r c p a tail(o:term label A):task A:=match op with ClosedTarget.prod_tag=>before l(selected Applied m c p r a tail o)
 | _=>before l(before r(before a(immediate Absent m c p tail o)))end.
Definition fresh_rules posi neg:option(graph label nat):=let v:=@var label nat in match neg,posi with
 |Route,Old(D.Old(Q.New(Q.FPlain k)))=>Some(act(plain k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)))
 |Route,Old(D.Old(Q.New Q.FBound))=>Some(act(selected Local(v 4)(v 5)(v 0)(v 1)(v 2)(v 3)(v 6)))
 |Route,Old(D.Old(Q.New Q.FGlobal))=>Some(act(statement(v 4)(v 5)(v 1)(node(New ForGlobal)[v 0;v 2;v 3;v 6])))
 |Route,Old(D.Old(Q.New Q.FMissing))=>Some(act(immediate Absent(v 2)(v 3)(v 0)(v 1)(v 4)))
 |Resume,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))))))=>Some(equation(v 0)(v 1))
 |Copy k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))))))=>Some(each k(v 2)(v 0)(node(New(Packed k))[v 3;v 1;v 4;v 5;v 6]))
 |Packed k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.Packed))))))))))))))))))=>Some(equation(v 1)(node(New(First k))[v 0;v 2;v 3;v 4;v 5;v 6]))
 |First k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsCons))))))))))))))))))=>Some(equation(v 1)(node(New(Skip k))[v 0;v 2;v 3;v 4;v 5;v 6;v 7]))
 |Skip k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsNil))))))))))))))))))=>Some(act(singleton k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)))
 |Skip k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsCons))))))))))))))))))=>Some(equation(v 1)(node(New(Last k))[v 2;v 0;v 3;v 4;v 5;v 6;v 7;v 8]))
 |Last k,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(L.New L.FieldsNil))))))))))))))))))=>Some(act(pair k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)))
 |ForGlobal,Old(D.New D.Found)=>Some(act(before(v 2)(selected Global(v 0)(v 1)(v 4)(v 5)(v 3)(v 6)(v 7))))
 |ForUse,Old(D.New D.Found)=>Some(act(before(v 2)(opening(v 0)(v 3)(node(New ProductHead)[v 1;v 4;v 5;v 6;v 7]))))
 |ForGlobal,Old(D.New D.Missing)|ForUse,Old(D.New D.Missing)=>Some(act(before(v 2)(before(v 4)(immediate Absent(v 0)(v 1)(v 3)(v 5)(v 6)))))
 |ProductHead,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.New Br.Leaf))))))))=>Some(act(before(v 3)(immediate Absent(v 0)(v 1)(v 2)(v 4)(v 5))))
 |ProductHead,Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(Br.New(Br.Fork op)))))))))=>Some(act(disjoint op(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(D.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(D.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:Br.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k|x:template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(D.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old D.pos pos D.aux aux D.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)D.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma br_rules x y:table(br x)(br y)=option_map(place br)(Br.table x y).
Proof. unfold br;rewrite inherited,D.inherited,Q.bnd_rules,Bnd.inherited,RadixRAMCast.inherited,RadixRAMMark.inherited;destruct(Br.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma loc_rules x y:table(loc x)(loc y)=option_map(place loc)(L.table x y).
Proof. unfold loc;rewrite inherited,D.inherited,Q.bnd_rules,Bnd.cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.inherited;
 destruct(L.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,D.word,Q.word,Bnd.word,Br.word,RadixRAMContract.word,RadixRAMSubstitute.word,RadixRAMPrefix.word,RadixRAMToken.word,RadixRAMIndex.word,RadixRAMCursor.word,RadixRAMPaths.word,RadixRAMLiteral.word,L.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma d_word {A D0:Set} k(f:A->term label D0):sub_term f(rename Old(@D.word A k))=word k. Proof. word_proof k. Qed.
Lemma br_word {A D0:Set} k(f:A->term label D0):sub_term f(rename br(@Br.word A k))=word k. Proof. word_proof k. Qed.
Lemma loc_word {A D0:Set} k(f:A->term label D0):sub_term f(rename loc(@L.word A k))=word k. Proof. word_proof k. Qed.
Definition val {A:Set} r:=rename Old(@D.val A r).
Lemma d_value {A D0:Set} x(f:A->term label D0):sub_term f(rename Old(@D.val A x))=val x.
Proof. destruct x as[[[s a]e]|];[unfold val;change(sub_term f(rename Old(node(D.Old(Q.bnd(Bnd.gate(RadixRAMTrie.Value s))))[D.word a;D.word e]))=rename Old(node(D.Old(Q.bnd(Bnd.gate(RadixRAMTrie.Value s))))[D.word a;D.word e]));cbn[rename sub_term map];now rewrite !d_word|reflexivity]. Qed.
Lemma d_store {A D0:Set} t(f:A->term label D0):sub_term f(rename Old(@D.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Tip)))[D.val(Some(s,a,e))]))=
     rename Old(node(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Tip)))[D.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite d_value.
 - change(sub_term f(rename Old(node(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Pair)))[D.store l;D.store r]))=rename Old(node(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Pair)))[D.store l;D.store r]));cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma loc_store {A D0:Set} t(f:A->term label D0):sub_term f(rename loc(@L.store A t))=store t.
Proof. rewrite <-(@d_store A D0 t f);unfold D.store,Q.store,Bnd.store,L.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma br_store {A D0:Set} t(f:A->term label D0):sub_term f(rename br(@Br.store A t))=store t.
Proof. rewrite <-(@d_store A D0 t f);unfold D.store,Q.store,Bnd.store,Br.store,RadixRAMCursor.store,RadixRAMPaths.store,RadixRAMLiteral.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma lift_loc_word {A:Set} k:rename loc(@L.word A k)=word k. Proof. word_proof k. Qed.
Lemma loc_list {A D0:Set} ws(f:A->term label D0):sub_term f(rename loc(@L.fields A ws))=fields ws.
Proof. unfold fields;induction ws;cbn[L.fields rename sub_term map];now rewrite ?IHws,?loc_word,?lift_loc_word. Qed.
Lemma loc_schedule {A D0:Set} k(f:A->term label D0):sub_term f(rename loc(@L.schedule A(sites k)))=schedule k.
Proof. destruct k;reflexivity. Qed.
Lemma erasing {A:Set} k(z:task A):W.path pos table(act(before(word k)z))(2+length k)(2+length k)(act z).
Proof. destruct z as[a b];pose proof(@D.erase unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Resume)[a;b])D.pos pos D.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;rewrite d_word in G. replace(2+length k)with((1+length k)+1)by lia;eapply W.link;[exact G|apply W.one,W.firing;reflexivity]. Qed.
Lemma copying {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@D.copy unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)D.pos pos D.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !d_word in G. Qed.
Lemma socket {A:Set} w rs t p k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists ws n,W.path pos table(each k(store t)(word p)o)n n(equation(node(loc(L.New L.Packed))[store t;fields ws])o)/\
 Forall(fun x=>length x=w)ws/\map number ws=map(child(map I.decoded rs)(number p))(locations k)/\n<=length(sites k)*(42*w+69)+w+3.
Proof. intros M U P0 Size;destruct(@P.Fields.direct_fields unit w rs t(number p)p(sites k)(var tt)M U P0 eq_refl Size(direct_sites k))as(ws&n&Trace&W&Num&C).
 pose proof(@W.transferred _ _ _ _ loc(fun _:unit=>o)L.pos pos L.table table(fun _=>eq_refl)loc_rules _ _ _ _ Trace)as G;
 cbn[L.each L.packed graft place rename sub_graph sub_term map]in G;rewrite loc_store,loc_word,loc_list,loc_schedule in G.
 exists ws,n;split;[exact G|split;[exact W|split;[unfold locations;now rewrite map_map|exact C]]]. Qed.
Definition parse_fields {A:Set} k ws m c p extra tail(o:term label A):task A:=match ws with [a]=>singleton k(word a)m c p extra tail o
 |[a;b]=>pair k(word a)(word b)m c p extra tail o|_=>immediate Absent m c p tail o end.
Lemma field_cons {A:Set} x xs:@fields A(x::xs)=node(loc(L.New L.FieldsCons))[word x;fields xs].
Proof. unfold fields;cbn[L.fields rename map];now rewrite lift_loc_word. Qed.
Lemma parse_path {A:Set} k ws m c p extra tail(o:term label A):length ws=length(sites k)->
 exists n,W.path pos table(equation(node(loc(L.New L.Packed))[m;fields ws])(node(New(Packed k))[c;p;extra;tail;o]))n n(act(parse_fields k ws m c p extra tail o))/\n<=4.
Proof. destruct k,ws as[|a[|b[|x xs]]];cbn[sites length];intro Eq0;try discriminate;rewrite ?field_cons,?field_cons;first[exists(1+(1+1));split;[do 2(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply W.one,W.firing;reflexivity|lia]|
 exists(1+(1+(1+1)));split;[do 3(eapply W.link;[apply W.one,W.firing;reflexivity|]);apply W.one,W.firing;reflexivity|lia]]. Qed.
Lemma gather_fields {A:Set} w rs t p k c extra tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists ws n,W.path pos table(act(gather k(store t)c(word p)extra tail o))n n(act(parse_fields k ws(store t)c(word p)extra tail o))/\
 Forall(fun x=>length x=w)ws/\map number ws=map(child(map I.decoded rs)(number p))(locations k)/\n<=87*w+150.
Proof. intros M U P0 Lim;destruct(@socket A w rs t p k(node(New(Packed k))[c;word p;extra;tail;o])M U P0 Lim)as(ws&i&Path&W&Num&C).
 assert(Len:length ws=length(sites k))by(apply(f_equal (@length nat))in Num;unfold locations in Num;now rewrite !length_map in Num).
 destruct(@parse_path A k ws(store t)c(word p)extra tail o Len)as(j&Run&Cj).
 exists ws,((1+2*length p)+(1+(i+j)));split;[eapply W.link;[apply copying|];eapply W.link with(h:=each k(store t)(word p)(node(New(Packed k))[c;word p;extra;tail;o]));[apply W.one,W.firing;destruct k;reflexivity|];eapply W.link;[exact Path|exact Run]|split;[exact W|split;[exact Num|destruct k;cbn[sites length]in C;lia]]]. Qed.
Definition outcome {A:Set} d m c p tail(o:term label A):=act(selected(shape d)m c p(word(first d))(word(second d))tail o).
Definition shared xs count j arg:=let u:=statement_address xs 0 count j in if j<?count then if is_pi xs u then applied(raw_at(child xs u 1))(erased_at arg)else RecordRequests.missing else RecordRequests.missing.
Definition model xs count(f:Q.fact nat):=match f with Q.Bound p k d=>weakened k(erased_at d)|Q.Foreign p j dep=>if j<?count then weakened dep(raw_at(statement_address xs 0 count j))else RecordRequests.missing
 |Q.Missing _=>RecordRequests.missing|Q.Plain k p a=>let s:=child xs p in match k with P.Universe=>literal(single(known_rank 0))|P.Product=>component_rank p|P.Lambda=>literal(virtual_product(erased_at(s 0))(raw_at(s 1)))
 |P.Apply=>applied(raw_at(s 1))(erased_at(s 3))|P.Cast=>literal(single(erased_at(s 1)))|P.Use=>shared xs count a(s 0)|_=>RecordRequests.missing end end.
Definition guarded count(f:Q.fact nat):=match f with Q.Foreign _ j _ |Q.Plain P.Use _ j=>j<count|_=>True end.
Lemma local_payload xs p k:tag_at xs p=Some(eVar k)->payloads xs p=k.
Proof. unfold tag_at,payloads;destruct(nth_error xs p)as[[[t|]e]|];try discriminate;cbn[Framing.code];intro E0;injection E0 as ->;reflexivity. Qed.
Lemma maps_source xs count f:RadixRAMScopeFacts.correct xs(Q.numeric f)->guarded count(Q.numeric f)->
 model xs count(Q.numeric f)=source xs(file_indices xs count)(number(address f)).
Proof.
 destruct f as[k p a|p k d|p j dep|p];cbn[Q.numeric model address guarded RadixRAMScopeFacts.correct].
 - intros(t&Tg&Kind&A0&Non1&Non2)Guard;unfold source;rewrite Tg;cbn[file_indices statement_pos];destruct t;cbn[P.classify Evt.arg_of]in Kind,A0;subst k;cbn[Evt.argument]in A0;try congruence;try reflexivity.
   cbn[model Q.numeric Evt.argument];unfold shared;cbn[guarded Q.numeric Evt.argument]in Guard;rewrite(proj2(Nat.ltb_lt _ _)Guard);now rewrite <-A0.
 - intros(k0&Tg&L0&Sh&Dom)_;unfold source;rewrite Tg,(proj2(Nat.ltb_lt _ _)L0);cbn[file_indices local_type];unfold local_pointer;rewrite (@local_payload xs _ _ Tg),Sh,Dom;reflexivity.
 - intros[Tg Depth]Guard;unfold source;rewrite Tg,Depth,(proj2(Nat.ltb_lt _ _)Guard);reflexivity.
 - intros(k&Tg&Lim)_;unfold source;rewrite Tg,(proj2(Nat.ltb_ge _ _)Lim);reflexivity. Qed.
Definition answer {A:Set} m c id opt(o:term label A):=match opt with Some p=>equation(node(Old(D.New D.Found))[m;c;id;word p])o|None=>equation(node(Old(D.New D.Missing))[m;c;id])o end.
Lemma statement_at {A:Set} w rs t c id(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length c=w->length id=w->
 exists opt n,W.path pos table(act(statement(store t)(word c)(word id)o))n n(answer(store t)(word c)(word id)opt o)/\
 (match opt with Some p=>length p=w/\number id<number c/\number p=statement_address(map I.decoded rs)0(number c)(number id)|None=>number c<=number id end)/\n<=27*w+41.
Proof. intros M U C Id;destruct(@D.declaration unit w rs t c id(var tt)M U C Id)as(opt&n&Trace&Val&Cost);exists opt,n;split;[|auto].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)D.pos pos D.table table(fun _=>eq_refl)inherited _ _ _ _ Trace)as G.
 destruct opt;cbn[D.choose D.response D.found D.missing graft place rename sub_graph sub_term map]in G;now rewrite !d_store,!d_word in G. Qed.
Definition empty_desc:description(list bool):=Desc Absent [] [].
Local Ltac dispose := match goal with |-W.path _ _ ?src (2+length ?bs) _ _ =>
 let normalized:=eval cbn[sub_graph sub_term list_rect map List.app load nth act before selected immediate singleton pair parse_fields disjoint fst snd]in src in
 lazymatch normalized with equation _ (node _ [node _ [?x;?y]])=> exact(@erasing _ bs(x,y))|act(_,node _[node _[?x;?y]])=> exact(@erasing _ bs(x,y))| _=>match goal with |-W.path _ _ _ _ _ (outcome ?d ?m ?c ?p ?t ?o)=>exact(@erasing _ bs(selected(shape d)m c p(word(first d))(word(second d))t o)) end end end.
Lemma global_case {A:Set} w rs t c p id depth tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length c=w->length id=w->length depth=w->
 exists d n,W.path pos table(act(statement(store t)(word c)(word id)(node(New ForGlobal)[word p;word depth;tail;o])))n n(outcome d(store t)(word c)(word p)tail o)/\
 width w d/\read_desc(number p)d=model(map I.decoded rs)(number c)(Q.numeric(Q.Foreign p id depth))/\n<=29*w+46.
Proof. intros M U C Id V;destruct(@statement_at A w rs t c id(node(New ForGlobal)[word p;word depth;tail;o])M U C Id)as(opt&i&Run&Dc&Cost);destruct opt as[a|].
 - destruct Dc as[Wa[Valid Ny]];exists(Desc Global depth a),(i+(1+(2+length id)));split;[eapply W.link;[exact Run|];eapply W.link;[apply W.one,W.firing;reflexivity|dispose]|split;[unfold width;cbn[first second shape];lia|split;[cbn[model Q.numeric read_desc shape first second];now rewrite(proj2(Nat.ltb_lt _ _)Valid),Ny|lia]]].
 - exists empty_desc,(i+(1+((2+length id)+(2+length depth))));split;[eapply W.link;[exact Run|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[dispose|dispose]|split;[unfold empty_desc,width;cbn;lia|split;[cbn[model Q.numeric read_desc shape first second empty_desc];now rewrite(proj2(Nat.ltb_ge _ _)Dc)|lia]]]. Qed.
Definition codomain xs u arg:=if is_pi xs u then applied(raw_at(child xs u 1))(erased_at arg)else RecordRequests.missing.
Lemma product_case {A:Set} w rs t u x c p a tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length u=w->length a=w->placed(map I.decoded rs)(number u)(raw_node x)->
 exists d n,W.path pos table(act(opening(store t)(word u)(node(New ProductHead)[c;p;word a;tail;o])))n n(outcome d(store t)c p tail o)/\width w d/\
 (forall site,read_desc site d=codomain(map I.decoded rs)(number u)(number a))/\n<=30*w+50.
Proof.
 intros M U Size Wu Wa X;destruct(@Br.raw_children unit w rs t u x(var tt)M U Size Wu X)as[i[Trace Cost]].
 pose proof(@W.transferred _ _ _ _ br(fun _:unit=>node(New ProductHead)[c;p;word a;tail;o])Br.pos pos Br.table table(fun _=>eq_refl)br_rules _ _ _ _ Trace)as G.
 unfold codomain;rewrite (@ordinary_pi _ _ _ X);destruct x as[z|z|z|op l r];cbn[Br.open_root Br.opened Br.shape graft place rename sub_graph sub_term map]in G;rewrite !br_store,!br_word in G.
 1-3:exists empty_desc,(i+(1+(2+length a)));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|dispose]|split;[unfold width,empty_desc;cbn;lia|split;[reflexivity|lia]]].
 destruct(@Br.children_fields w rs u op l r U Size Wu X)as[Wl[Wr[Nl[Nr[Pl Pr]]]]].
 assert(Rr:number(Br.right_child rs u)=child(map I.decoded rs)(number u)1)by(unfold Br.right_child;rewrite RadixRAMChild.end_exact,Nl;reflexivity).
 destruct op;[| |].
 1:{exists(Desc Applied(Br.right_child rs u)a),(i+(1+(2+length(Br.left_child u))));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|dispose]|split;[unfold width;cbn;lia|split;[intro site;cbn[read_desc shape first second];now rewrite Rr|lia]]]. }
 all:exists empty_desc,(i+(1+((2+length(Br.left_child u))+((2+length(Br.right_child rs u))+(2+length a)))));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[dispose|];eapply W.link;[dispose|dispose]|split;[unfold width,empty_desc;cbn;lia|split;[reflexivity|lia]]]. Qed.
Lemma use_case {A:Set} w rs t f c p id a tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->length id=w->length a=w->
 number c=entries f->placed(map I.decoded rs)0(library_node f)->
 exists d n,W.path pos table(act(statement(store t)(word c)(word id)(node(New ForUse)[word p;word a;tail;o])))n n(outcome d(store t)(word c)(word p)tail o)/\width w d/\
 read_desc(number p)d=shared(map I.decoded rs)(number c)(number id)(number a)/\n<=58*w+94.
Proof.
 intros M U Size C Id A0 Count X;destruct(@statement_at A w rs t c id(node(New ForUse)[word p;word a;tail;o])M U C Id)as(opt&i&Run&Dc&Cost);destruct opt as[u|].
 - destruct Dc as[Wu[Valid Nu]];destruct(@encoded_declaration _ f 0(number id)X ltac:(lia))as(old&proof&T&Ord&At&V&P0&Pos);rewrite <-Count,<-Nu in Pos.
   destruct(@product_case A w rs t u T(word c)(word p)a tail o M U Size Wu A0 Pos)as(d&n&Path&W&Law&Co).
   exists d,(i+(1+((2+length id)+n)));split;[eapply W.link;[exact Run|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[dispose|exact Path]|split;[exact W|split;[unfold shared;rewrite(proj2(Nat.ltb_lt _ _)Valid),Law,Nu;reflexivity|lia]]].
 - exists empty_desc,(i+(1+((2+length id)+(2+length a))));split;[eapply W.link;[exact Run|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[dispose|dispose]|split;[unfold empty_desc,width;cbn;lia|split;[unfold shared;now rewrite(proj2(Nat.ltb_ge _ _)Dc)|lia]]]. Qed.
Definition kind_of k:=match k with LambdaField=>P.Lambda|ApplyField=>P.Apply|CastField=>P.Cast|UseField=>P.Use end.
Lemma fields_case {A:Set} w rs t file c p a k tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->length p=w->length a=w->S(number p)<2^w->
 number c=entries file->placed(map I.decoded rs)0(library_node file)->
 exists d n,W.path pos table(act(gather k(store t)(word c)(word p)(word a)tail o))n n(outcome d(store t)(word c)(word p)tail o)/\
 width w d/\read_desc(number p)d=model(map I.decoded rs)(number c)(Q.numeric(Q.Plain(kind_of k)p a))/\n<=145*w+244.
Proof.
 intros M U Size C Pp A0 Lim Count X;destruct(@gather_fields A w rs t p k(word c)(word a)tail o M U Pp Lim)as(ws&i&Run&W&Num&Cost).
 destruct k,ws as[|x[|y[|z more]]];cbn[map locations sites L.offset]in Num;try discriminate;injection Num as Nx Ny||injection Num as Nx;
 cbn[parse_fields]in Run;assert(Wx:length x=w)by(rewrite Forall_forall in W;apply W;cbn;auto);try assert(Wy:length y=w)by(rewrite Forall_forall in W;apply W;cbn;auto).
 - exists(Desc Product x y),(i+(2+length a));split;[eapply W.link;[exact Run|dispose]|split;[unfold width;cbn;lia|split;[cbn[read_desc shape first second kind_of model Q.numeric];now rewrite Nx,Ny|lia]]].
 - exists(Desc Applied x y),(i+(2+length a));split;[eapply W.link;[exact Run|dispose]|split;[unfold width;cbn;lia|split;[cbn[read_desc shape first second kind_of model Q.numeric];now rewrite Nx,Ny|lia]]].
 - exists(Desc Erased x []),(i+(2+length a));split;[eapply W.link;[exact Run|dispose]|split;[unfold width;cbn;lia|split;[cbn[read_desc shape first second kind_of model Q.numeric];now rewrite Nx|lia]]].
 - destruct(@use_case A w rs t file c p a x tail o M U Size C A0 Wx Count X)as(d&n&Trace&Wd&V&Dc);exists d,(i+n);split;[eapply W.link;[exact Run|exact Trace]|split;[exact Wd|split;[rewrite V,Nx;reflexivity|lia]]]. Qed.
Lemma plain_fire {A:Set} k(p a tail m c o:term label A):W.path pos table(enter(node(Old(D.Old(Q.New(Q.FPlain k))))[p;a;tail])m c o)1 1(act(plain k p a tail m c o)).
Proof. apply W.one,W.firing;destruct k;reflexivity. Qed.
Theorem resolve_row {A:Set} w rs t file c f tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->Q.width w f->
 number(address f)<length rs->number c=entries file->placed(map I.decoded rs)0(library_node file)->
 exists d n,W.path pos table(enter(one f tail)(store t)(word c)o)n n(outcome d(store t)(word c)(word(address f))tail o)/\
 width w d/\read_desc(number(address f))d=model(map I.decoded rs)(number c)(Q.numeric f)/\n<=145*w+245.
Proof.
 intros M U Size C Wf Range Count X;destruct f as[k p a|p sh dom|p id dep|p];cbn[Q.width address]in Wf,Range|-*.
 - destruct Wf as[Pp A0];destruct k.
   all:try match goal with |-context[one(Q.Plain ?k _ _) _]=>let typ:=match k with P.Lambda=>constr:(LambdaField)|P.Apply=>constr:(ApplyField)|P.Cast=>constr:(CastField)|P.Use=>constr:(UseField)end in
     destruct(@fields_case A w rs t file c p a typ tail o M U Size C Pp A0 ltac:(lia)Count X)as(d&i&Run&W&Law&Cost);
     exists d,(1+i);split;[eapply W.link;[apply plain_fire|exact Run]|split;[exact W|split;[exact Law|lia]]]end.
   all:match goal with |-context[one(Q.Plain ?k _ _) _]=>let tag:=match k with P.Product=>constr:(Component)|P.Universe=>constr:(ZeroRank)|_=>constr:(Absent)end in
     exists(Desc tag [] []),(1+(2+length a));split;[eapply W.link;[apply plain_fire|dispose]|split;[unfold width;cbn;lia|split;[reflexivity|lia]]]end.
 - destruct Wf as[Pp[Sh Dom]];exists(Desc Local sh dom),1;split;[apply W.one,W.firing;reflexivity|split;[unfold width;cbn;lia|split;[reflexivity|lia]]].
 - destruct Wf as[Pp[Id Dep]];destruct(@global_case A w rs t c p id dep tail o M U C Id Dep)as(d&i&Run&W&Law&Cost);exists d,(1+i);split;[eapply W.link;[apply W.one,W.firing;reflexivity|exact Run]|split;[exact W|split;[exact Law|lia]]].
 - exists empty_desc,1;split;[apply W.one,W.firing;reflexivity|split;[unfold width,empty_desc;cbn;lia|split;[reflexivity|lia]]]. Qed.
Theorem source_at {A:Set} w rs t file c f tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->Q.width w f->
 number c=entries file->placed(map I.decoded rs)0(library_node file)->RadixRAMScopeFacts.correct(map I.decoded rs)(Q.numeric f)->guarded(number c)(Q.numeric f)->
 exists d n,W.path pos table(enter(one f tail)(store t)(word c)o)n n(outcome d(store t)(word c)(word(address f))tail o)/\width w d/\
 read_desc(number(address f))d=source(map I.decoded rs)(file_indices(map I.decoded rs)(number c))(number(address f))/\n<=145*w+245.
Proof.
 intros M U Size C W Count X Good Valid;assert(Range:number(address f)<length rs).
 { assert(Exists:exists tg,tag_at(map I.decoded rs)(number(address f))=Some tg)by(clear -Good;destruct f;cbn[address Q.numeric RadixRAMScopeFacts.correct]in Good|-*;repeat match goal with H:ex _|-_=>destruct H as[? H]|H:_ /\ _|-_=>destruct H end;eexists;eassumption).
   destruct Exists as[tg At];unfold tag_at in At;destruct(nth_error(map I.decoded rs)(number(address f)))eqn:Fetched;try discriminate;rewrite <-(@length_map _ _ I.decoded rs);apply nth_error_Some;congruence. }
 destruct(@resolve_row A w rs t file c f tail o M U Size C W Range Count X)as(d&n&Run&Wd&Law&Cost);exists d,n;split;[exact Run|split;[exact Wd|split;[rewrite Law;now apply maps_source|exact Cost]]]. Qed.
Definition templates:=[LambdaField;ApplyField;CastField;UseField].
Definition descriptors:=[Absent;ZeroRank;Component;Local;Global;Product;Applied;Erased].
Definition controls:=[Route;Resume;ForGlobal;ForUse;ProductHead;Selected]++map Info descriptors++flat_map(fun k=>[Copy k;Packed k;First k;Skip k;Last k])templates.
Definition labels:=map Old D.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,D.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Print Assumptions source_at.
Print Assumptions resolve_row.
Print Assumptions signature.
Print Assumptions finite_signature.
