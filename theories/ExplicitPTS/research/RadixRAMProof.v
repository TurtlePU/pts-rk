From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout.
From PTSrk.ExplicitPTS.research Require RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module Fields.
Import RadixRAMLocal.
Definition direct l:=down l=false.
Lemma width_field {A:Set} w rs t p k l(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->direct l->
 exists y d,W.path pos table(state(store t)(word k)(program l o))d d(state(store t)(word y)o)/\length y=w/\number y=child(map I.decoded rs)p(offset l)/\d<=40*w+64.
Proof.
 intros M U L V Bound Flat;destruct(@RadixRAMChild.child_address unit w rs t p k(offset l)(var tt) M U L V Bound)as[y[d[P[Len[N C]]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMChild.pos pos RadixRAMChild.table table(fun _=>eq_refl)inherited _ _ _ _ P)as Run.
 cbn[RadixRAMChild.state RadixRAMChild.at_child graft place rename sub_graph sub_term map]in Run;rewrite !sub_word,!sub_store,jump_sub in Run.
 exists y,d;split;[unfold program;unfold direct in Flat;now rewrite Flat|split;[exact Len|split;[exact N|destruct l;cbn[offset]in C;lia]]]. Qed.
Lemma direct_fields {A:Set} w rs t p k ls(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length k=w->number k=p->S p<2^w->Forall direct ls->
 exists ws d,W.path pos table(each(schedule ls)(store t)(word k)o)d d(packed(store t)(fields ws)o)/\
 Forall(fun v=>length v=w)ws/\map number ws=map(fun l=>child(map I.decoded rs)p(offset l))ls/\d<=length ls*(42*w+69)+w+3.
Proof.
 intros M U L V Bound All;revert o;induction All as[|l ls D All IH];intro o.
 - exists[],(1+((1+length k)+1));split;[|split;[constructor|split;[reflexivity|cbn[length Nat.mul];lia]]].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply erase|apply W.one,W.firing;reflexivity].
 - destruct(@width_field A w rs t p k l(node(New Collected)[word k;schedule ls;o]) M U L V Bound D)as[y[d[P[Y[N C]]]]].
   destruct(IH(node(New Prepend)[word y;o]))as[ys[a[Q[Widths[Es Cost]]]]];exists(y::ys),(1+((1+2*length k)+(1+(d+(1+(a+1))))));split.
   + eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link with(h:=state(store t)(word k)(program l(node(New Collected)[word k;schedule ls;o])));[apply W.one,W.firing;destruct l;reflexivity|].
     eapply W.link;[exact P|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Q|apply W.one,W.firing;reflexivity].
   + split;[constructor;assumption|split;[cbn[map];now rewrite N,Es|cbn[length Nat.mul];lia]]. Qed.
End Fields.
Inductive kind:Set:=LocalVar|GlobalVar|Universe|Product|Lambda|Apply|Cast|Use|Entry|Other.
Definition classify t:=match t with eVar _=>LocalVar|eGlobal _=>GlobalVar|eSort _=>Universe|ePi=>Product|eLam=>Lambda|eApp=>Apply|eCast=>Cast|eUse _=>Use|Framing.entry=>Entry|_=>Other end.
Definition slots k:=let open:=RadixRAMLocal.C0 in match k with Product|Cast|Entry=>[open;RadixRAMLocal.C1]|Lambda=>[open;RadixRAMLocal.C2]|Apply=>[RadixRAMLocal.C2;RadixRAMLocal.C3]|Use=>[open]|_=>[]end.
Definition offsets k:=map RadixRAMLocal.offset(slots k).
Lemma slot_direct k:Forall Fields.direct(slots k).
Proof. destruct k;repeat constructor. Qed.
Inductive control:Set:=Save|Lookup|Data|Line(k:kind)|Scan(k:kind)|Close(k:kind)|Root(k:kind).
Inductive label:Set:=Old(s:RadixRAMBindings.label)|New(c:control).
Definition cur s:=Old(RadixRAMBindings.cur s).
Definition field s:=cur(RadixRAMCursor.paths(RadixRAMPaths.Old(RadixRAMLiteral.Old s))).
Definition gate s:=Old(RadixRAMBindings.gate s).
Definition row c:=Old(RadixRAMBindings.row c).
Definition drop c:=Old(RadixRAMBindings.drop c).
Definition nfield c:=field(RadixRAMLocal.New c).
Definition pos k:=match k with Old s=>RadixRAMBindings.pos s|New(Root _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMBindings.aux s|New Save|New Lookup=>2|New Data|New(Scan _)|New(Close _)=>3|_=>4 end.
Definition word {A:Set} k:=rename Old(@RadixRAMBindings.word A k).
Definition store {A:Set} t:=rename Old(@RadixRAMBindings.store A t).
Definition val {A:Set} r:=rename Old(@RadixRAMBindings.val A r).
Fixpoint schedule {A:Set} ls:term label A:=match ls with []=>node(nfield RadixRAMLocal.ScheduleNil)[]|l::rs=>node(nfield(RadixRAMLocal.ScheduleCons l))[schedule rs]end.
Fixpoint fields {A:Set} xs:term label A:=match xs with []=>node(nfield RadixRAMLocal.FieldsNil)[]|k::rs=>node(nfield RadixRAMLocal.FieldsCons)[word k;fields rs]end.
Definition each {A:Set} k m p(o:term label A):=equation(schedule(slots k))(node(nfield RadixRAMLocal.Each)[m;p;o]).
Definition start {A:Set} m p(o:term label A):=equation p(node(row Rows.Copy)[node(New Save)[m;o]]).
Definition result {A:Set} k m p a fs(o:term label A):=equation(node(New(Root k))[m;p;a;fs])o.
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Save,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))=>Some(equation (v 2)(node(gate RadixRAMTrie.Read)[(v 0);node(New Lookup)[(v 1);(v 3)]]))
 |Lookup,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New RadixRAMTrie.Reply)))))))))))))))))=>Some(equation(v 1)(node(New Data)[(v 0);(v 2);(v 3)]))
 |Data,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.New(RadixRAMTrie.Value s))))))))))))))))))=>Some(equation(v 1)(node(drop RadixRAMChild.Discard)[node(New(Line(classify(S.F.tag_of s))))[(v 2);(v 3);(v 0);(v 4)]]))
 |Line k,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.New RadixRAMChild.Gone)))))))))))))))=>Some(equation(v 1)(node(row Rows.Copy)[node(New(Scan k))[(v 0);(v 2);(v 3)]]))
 |Scan k,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied)))))))))))))))))))))))))=>Some(each k (v 2)(v 0)(node(New(Close k))[(v 1);(v 3);(v 4)]))
 |Close k,Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.Packed))))))))))))))=>Some(result k (v 0)(v 2)(v 3)(v 1)(v 4))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMBindings.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMBindings.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMBindings.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMBindings.pos pos RadixRAMBindings.aux aux RadixRAMBindings.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMBindings.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.






Lemma cur_rules x y:table(cur x)(cur y)=option_map(place cur)(RadixRAMCursor.table x y).
Proof. unfold cur;rewrite inherited,RadixRAMBindings.cur_rules;destruct(RadixRAMCursor.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma field_rules x y:table(field x)(field y)=option_map(place field)(RadixRAMLocal.table x y).
Proof. unfold field;rewrite cur_rules,RadixRAMCursor.path_rules,RadixRAMPaths.inherited,RadixRAMLiteral.inherited;destruct(RadixRAMLocal.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMBindings.word,RadixRAMLocal.word,RadixRAMChild.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@RadixRAMBindings.word A k))=word k. Proof. word_proof k. Qed.
Lemma field_word {A D:Set} k(f:A->term label D):sub_term f(rename field(@RadixRAMLocal.word A k))=word k. Proof. word_proof k. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename Old(@RadixRAMBindings.val A r))=val r.
Proof. destruct r as[[[s a]e]|];[change(sub_term f(rename Old(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]))=val(Some(s,a,e)));cbn[rename sub_term map];now rewrite !sub_word|reflexivity]. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@RadixRAMBindings.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(RadixRAMBindings.gate RadixRAMTrie.Tip)[RadixRAMBindings.val(Some(s,a,e))]))=
    rename Old(node(RadixRAMBindings.gate RadixRAMTrie.Tip)[RadixRAMBindings.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite sub_val.
 - change(sub_term f(rename Old(node(RadixRAMBindings.gate RadixRAMTrie.Pair)[RadixRAMBindings.store l;RadixRAMBindings.store r]))=
    rename Old(node(RadixRAMBindings.gate RadixRAMTrie.Pair)[RadixRAMBindings.store l;RadixRAMBindings.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.
Lemma field_store {A D:Set} t(f:A->term label D):sub_term f(rename field(@RadixRAMLocal.store A t))=store t.
Proof. rewrite <-(@sub_store A D t f);unfold RadixRAMBindings.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma field_schedule {A D:Set} ls(f:A->term label D):sub_term f(rename field(@RadixRAMLocal.schedule A ls))=schedule ls.
Proof. induction ls;cbn[RadixRAMLocal.schedule schedule rename sub_term map];now rewrite ?IHls. Qed.
Lemma field_list {A D:Set} ls(f:A->term label D):sub_term f(rename field(@RadixRAMLocal.fields A ls))=fields ls.
Proof. induction ls;cbn[RadixRAMLocal.fields fields rename sub_term map];now rewrite ?IHls,?field_word. Qed.
Local Ltac from_bind o P:=let G:=fresh in pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)RadixRAMBindings.pos pos RadixRAMBindings.table table(fun _=>eq_refl)inherited _ _ _ _ P)as G;
 cbn[RadixRAMBindings.fetch graft place rename sub_graph sub_term map]in G;rewrite ?sub_store,?sub_word,?sub_val in G;exact G.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@RadixRAMBindings.copy unit k(var tt))as P;from_bind o P. Qed.
Lemma erase {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(drop RadixRAMChild.Discard)[o]))(1+length k)(1+length k)(equation(node(drop RadixRAMChild.Gone)[])o).
Proof. pose proof(@RadixRAMBindings.erase unit k(var tt))as P;from_bind o P. Qed.
Lemma read_at {A:Set} w rs t p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->
 exists d,W.path pos table(equation(store t)(node(gate RadixRAMTrie.Read)[word p;o]))d d(equation(node(gate RadixRAMTrie.Reply)[store t;val(nth_error rs(number p))])o)/\d<=7*w+8.
Proof. intros[F Rows] U P;destruct(@RadixRAMBindings.read unit p t(var tt)ltac:(now rewrite P))as[n[R C]];rewrite (Rows _ P)in R,C;exists n;split;[from_bind o R|].
 destruct(nth_error rs(number p))as[[[s a]e]|]eqn:At;[pose proof(proj1(Forall_forall _ _) U _ (nth_error_In _ _ At))as[La Le];cbn [fst snd]in La,Le|];cbn[RadixRAMTrie.entry_fee]in C;lia. Qed.
Lemma children {A:Set} w rs t p k(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length p=w->S(number p)<2^w->
 exists ws d,W.path pos table(each k(store t)(word p)o)d d(equation(node(nfield RadixRAMLocal.Packed)[store t;fields ws])o)/\
 Forall(fun v=>length v=w)ws/\map number ws=map(child(map I.decoded rs)(number p))(offsets k)/\d<=length(slots k)*(42*w+69)+w+3.
Proof. intros M U P N;destruct(@Fields.direct_fields unit w rs t(number p)p(slots k)(var tt)M U P eq_refl N(slot_direct k))as[ws[d[G0[W[Val C]]]]];exists ws,d;split;[|split;[exact W|split;[unfold offsets;now rewrite map_map|exact C]]].
 pose proof(@W.transferred _ _ _ _ field(fun _:unit=>o)RadixRAMLocal.pos pos RadixRAMLocal.table table(fun _=>eq_refl)field_rules _ _ _ _ G0)as G.
 cbn[RadixRAMLocal.each RadixRAMLocal.packed graft place rename sub_graph sub_term map]in G;now rewrite !field_store,field_word,field_list,field_schedule in G. Qed.
Lemma roots s a:classify(S.F.tag_of s)=classify(S.scope_tag(s,a)).
Proof. unfold classify,S.scope_tag;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);reflexivity. Qed.
Lemma scan_fire {A:Set} k(m p a o:term label A):W.path pos table(equation(node(row Rows.Copied)[p;p])(node(New(Scan k))[m;a;o]))1 1(each k m p(node(New(Close k))[p;a;o])).
Proof. apply W.one,W.firing;destruct k;reflexivity. Qed.
Theorem proof_site {A:Set} w rs t p x(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->placed(map I.decoded rs)(number p)x->
 let k:=classify(top x)in exists a ws d,W.path pos table(start(store t)(word p)o)d d(result k(store t)(word p)(word a)(fields ws)o)/\
 length a=w/\(forall s,top x=eVar s \/top x=eGlobal s \/top x=eSort s \/top x=eUse s->number a=s)/\
 Forall(fun v=>length v=w)ws/\map number ws=map(child(map I.decoded rs)(number p))(offsets k)/\d<=100*w+170.
Proof. intros M U Size P X k;destruct(@RadixRAMPaths.row_head w rs(number p)x U X)as[s[a[e[At[Tag[La Le]]]]]].
 assert(Sh:classify(S.F.tag_of s)=k)by(unfold k;now rewrite (@roots s a),Tag).
 pose proof(@located_size _ _ _ X)as Limit;rewrite length_map in Limit;pose proof(nonempty_size x)as Positive.
 destruct(@children A w rs t p k(node(New(Close k))[word p;word a;o])M U P ltac:(lia))as[ws[d[G[W[Val C]]]]].
 destruct(@read_at A w rs t p(node(New Lookup)[word p;o])M U P)as[j[R C1]];rewrite At in R.
 exists a,ws,((1+2*length p)+(1+(j+(1+(1+((1+length e)+(1+((1+2*length p)+(1+(d+1))))))))));split.
 - eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact R|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|].
   eapply W.link;[apply erase|];rewrite Sh;eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply scan_fire|];eapply W.link;[exact G|apply W.one,W.firing;reflexivity].
 - split;[exact La|split;[|split;[exact W|split;[exact Val|destruct k;cbn[slots length]in C;lia]]]].
   intros jx;rewrite <-Tag;unfold S.scope_tag;cbn[fst snd];destruct(S.F.tag_of s);cbn[load_arg];try destruct(number a=?0);intuition congruence. Qed.
Definition kinds:=[LocalVar;GlobalVar;Universe;Product;Lambda;Apply;Cast;Use;Entry;Other].
Definition controls:=[Save;Lookup;Data]++flat_map(fun k=>[Line k;Scan k;Close k;Root k])kinds.
Definition labels:=map Old RadixRAMBindings.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMBindings.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Print Assumptions proof_site.
Print Assumptions signature.
Print Assumptions finite_signature.
