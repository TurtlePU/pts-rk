From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RAMParents RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope RAMDeclarations RAMScopeLanes RAMAncestors FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module V:=RadixRAMSource. Module D:=RadixRAMStatements. Module Q:=RadixRAMScopeRun. Module Evt:=RadixRAMEvents. Module P:=RadixRAMProof. Module Bnd:=RadixRAMBindings.
Definition code_of k:=let bits:=match k with V.Absent=>(false,false,false)|V.ZeroRank=>(true,false,false)|V.Component=>(false,true,false)|V.Local=>(true,true,false)
 |V.Global=>(false,false,true)|V.Product=>(true,false,true)|V.Applied=>(false,true,true)|V.Erased=>(true,true,true)end in let '(a,b,c):=bits in R.Small a b c false false false false.
Definition decode(s:R.small):=match R.a0 s,R.a1 s,R.a2 s with false,false,false=>V.Absent|true,false,false=>V.ZeroRank|false,true,false=>V.Component|true,true,false=>V.Local
 |false,false,true=>V.Global|true,false,true=>V.Product|false,true,true=>V.Applied|true,true,true=>V.Erased end.
Definition pack(d:V.description(list bool)):I.entry:=(code_of(V.shape d),V.first d,V.second d).
Definition unpack(x:I.entry):=let '(s,a,b):=x in V.Desc(decode s)a b.
Lemma decode_pack d:unpack(pack d)=d. Proof. destruct d as[[]??];reflexivity. Qed.
Record represents w (meaning:nat->view)(t:trie):Prop:=Holds{shape_of:fits w t;reads:forall k v,length k=w->RadixRAMTrie.read k t=Some v->V.width w(unpack v)/\V.read_desc(number k)(unpack v)=meaning(number k)}.
Definition occupied k t:=exists v,RadixRAMTrie.read k t=Some v.
Lemma empty_bank w f:represents w f Empty. Proof. constructor;[constructor|intros ?? _ H;rewrite empty_read in H;discriminate]. Qed.
Lemma fee w f t k:represents w f t->length k=w->entry_fee(RadixRAMTrie.read k t)<=2*w.
Proof. intros M W;destruct(RadixRAMTrie.read k t)as[[[s a]b]|]eqn:E0;[pose proof(V.width_bounds(proj1(reads M k W E0)))as Sizes;change(length a<=w/\length b<=w)in Sizes;change(length a+length b<=2*w);lia|cbn;lia]. Qed.
Lemma update w f t k d:represents w f t->length k=w->V.width w d->V.read_desc(number k)d=f(number k)->represents w f(write k(pack d)t).
Proof. intros M W U D0;constructor;[rewrite <-W;apply update_shape;now rewrite W;apply(shape_of M)|].
 intros j v Wj;rewrite read_write by(rewrite W;first[exact(shape_of M)|congruence]);destruct(list_eq_dec Bool.bool_dec k j)as[<-|N];[intro Eq0;injection Eq0 as <-;rewrite decode_pack;auto|apply(reads M j Wj)]. Qed.
Lemma presence w f t k d j:represents w f t->length k=w->length j=w->occupied j(write k(pack d)t)<->j=k\/occupied j t.
Proof. intros M K J;unfold occupied;rewrite read_write by(rewrite K;first[exact(shape_of M)|congruence]);destruct(list_eq_dec Bool.bool_dec k j)as[->|N];[split;[auto|intros; eexists;reflexivity]|split;[auto|intros[E0|E0];congruence]]. Qed.
Definition legitimate w xs count(f:Q.fact(list bool)):=Q.width w f/\RadixRAMScopeFacts.correct xs(Q.numeric f)/\V.guarded count(Q.numeric f).
Lemma rows_count t:forall ds,length(RadixRAMScopeFacts.rows ds t)=Evt.size_ t.
Proof. induction t;intro ds;cbn[RadixRAMScopeFacts.rows Evt.size_ length];rewrite ?length_app,?length_app,?IHt,?IHt1,?IHt2;cbn[length];lia. Qed.
Lemma file_count xs p f:length(Q.file_facts xs p f)<=nodes(library_node f).
Proof. unfold Q.file_facts;pose proof(@RadixRAMScopeFacts.annotate_events(Evt.file_plan xs p f)[][])as E0;rewrite app_nil_r in E0;cbn[Q.annotate]in E0;rewrite app_nil_r in E0;rewrite E0;cbn[snd];rewrite rows_count;apply Evt.file_count. Qed.
Lemma code_guards xs count c:forall p ds g h,g<=count->scoped_code g h c=true->Forall(V.guarded count)(RadixRAMScopeFacts.rows ds(Evt.code_plan xs p c)).
Proof.
 induction c;intros p ds g h Cap Ok;try destruct name;cbn[scoped_code scoped_name]in Ok;repeat rewrite andb_true_iff in Ok;try discriminate.
 all:cbn[Evt.code_plan RadixRAMScopeFacts.rows RadixRAMScopeFacts.own Evt.code_root Evt.pc Evt.syntax Evt.offset Evt.arg_of P.classify top proof_node Evt.binds Q.row_value];rewrite ?Forall_app,?Forall_app.
 all:repeat split;try solve[constructor;[unfold V.guarded;try destruct(Q.at_level ds k);try exact I;apply Nat.ltb_lt in Ok;lia|constructor]].
 all:try solve[constructor;[cbn[V.guarded];apply Nat.ltb_lt;tauto|constructor]].
 all:try solve[constructor;[cbn[V.guarded];assert(id<g)by(apply Nat.ltb_lt;tauto);lia|constructor]].
 all:repeat match goal with W:_ /\ _|-_=>destruct W end;first[eapply IHc1|eapply IHc2|eapply IHc];[exact Cap|eassumption]. Qed.
Lemma global_guards xs count f:scoped_file f=true->entries f<=count->forall p,Forall(V.guarded count)(RadixRAMScopeFacts.rows[](Evt.file_plan xs p f)).
Proof. induction f as[|f IH c target];intros Ok Cap p;cbn[scoped_file]in Ok;cbn[entries]in Cap;cbn[Evt.file_plan RadixRAMScopeFacts.rows];[repeat constructor|].
 rewrite !Forall_app;repeat rewrite andb_true_iff in Ok;split;[apply IH;[tauto|lia]|split;[eapply code_guards with(g:=entries f)(h:=0);[lia|tauto]|repeat constructor]]. Qed.
Lemma scoped_rows xs f:scoped_file f=true->Forall(V.guarded(entries f))(Q.file_facts xs 0 f).
Proof. intros Ok;unfold Q.file_facts;pose proof(@RadixRAMScopeFacts.annotate_events(Evt.file_plan xs 0 f)[][])as E0;rewrite app_nil_r in E0;cbn[Q.annotate]in E0;rewrite app_nil_r in E0;rewrite E0;cbn[snd];now apply global_guards. Qed.
Inductive control:Set:=Loop|Save|Publish|Put|Again|Nil|Cons|Built|Open|Finish|Ready.
Inductive label:Set:=Old(s:V.label)|New(c:control).
Definition bnd s:=Old(V.Old(D.Old(Q.bnd s))).
Definition gate x:=bnd(Bnd.gate x).
Definition row c:=Old(V.row c).
Definition pos k:=match k with Old s=>V.pos s|New Nil|New Cons|New Built|New Ready=>true|_=>false end.
Definition aux k:=match k with Old s=>V.aux s|New Nil=>0|New Open=>1|New Save|New Finish=>3|New Cons=>2|New Loop|New Again=>5|New Built=>4|New Ready=>6|New Publish=>7|New Put=>8 end.
Definition word {A:Set} x:=rename Old(@V.word A x).
Definition store {A:Set} t:=rename Old(@V.store A t).
Definition facts {A:Set} fs:=rename Old(@V.facts A fs).
Fixpoint indices {A:Set}(xs:list(list bool)):term label A:=match xs with []=>node(New Nil)[]|p::rs=>node(New Cons)[word p;indices rs]end.
Definition loop {A:Set} fs m c db ps(o:term label A):=equation fs(node(New Loop)[m;c;db;ps;o]).
Definition built {A:Set} m c db ps(o:term label A):=equation(node(New Built)[m;c;db;ps])o.
Definition ready {A:Set} m c db ps env h(o:term label A):=equation(node(New Ready)[m;c;db;ps;env;h])o.
Definition enter {A:Set} f m c(o:term label A):=equation f(node(Old(V.New V.Route))[m;c;o]).
Definition keep {A:Set} db k x y p(o:term label A):=equation db(node(gate RadixRAMTrie.Put)[p;node(gate(RadixRAMTrie.Value(code_of k)))[x;y];node(bnd(Bnd.New Bnd.Saved))[o]]).
Definition start {A:Set} m p(o:term label A):=equation p(node(Old(V.Old(D.Old(Q.src(RadixRAMBuild.New RadixRAMBuild.Zero)))))[node(Old(V.Old(D.Old(Q.New Q.Prepare))))[m;node(Old(V.Old(D.New D.Open)))[node(New Open)[o]]]]).
Definition fresh_rules posi neg:option(graph label nat):=let v:=@var label nat in match neg,posi with
 |Open,Old(V.Old(D.New D.Initialized))=>Some(loop(v 3)(v 0)(v 4)(node(gate RadixRAMTrie.Nil)[])(node(New Nil)[])(node(New Finish)[v 1;v 2;v 5]))
 |Finish,New Built=>Some(ready(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6))
 |Loop,Old(V.Old(D.Old(Q.New Q.FNil)))=>Some(built(v 0)(v 1)(v 2)(v 3)(v 4))
 |Loop,Old(V.Old(D.Old(Q.New(Q.FPlain k))))=>Some(enter(node(Old(V.Old(D.Old(Q.New(Q.FPlain k)))))[v 0;v 1;v 2])(v 3)(v 4)(node(New Save)[v 5;v 6;v 7]))
 |Loop,Old(V.Old(D.Old(Q.New Q.FBound)))=>Some(enter(node(Old(V.Old(D.Old(Q.New Q.FBound))))[v 0;v 1;v 2;v 3])(v 4)(v 5)(node(New Save)[v 6;v 7;v 8]))
 |Loop,Old(V.Old(D.Old(Q.New Q.FGlobal)))=>Some(enter(node(Old(V.Old(D.Old(Q.New Q.FGlobal))))[v 0;v 1;v 2;v 3])(v 4)(v 5)(node(New Save)[v 6;v 7;v 8]))
 |Loop,Old(V.Old(D.Old(Q.New Q.FMissing)))=>Some(enter(node(Old(V.Old(D.Old(Q.New Q.FMissing))))[v 0;v 1])(v 2)(v 3)(node(New Save)[v 4;v 5;v 6]))
 |Save,Old(V.New V.Selected)=>Some(equation(v 2)(node(row Rows.Copy)[node(New Publish)[v 3;v 0;v 1;v 4;v 5;v 6;v 7]]))
 |Publish,Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))))))))))))=>Some(equation(v 2)(node(New Put)[v 3;v 4;v 0;v 1;v 5;v 6;v 7;v 8]))
 |Put,Old(V.New(V.Info k))=>Some(keep(v 7)k(v 0)(v 1)(v 4)(node(New Again)[v 2;v 3;v 6;node(New Cons)[v 5;v 8];v 9]))
 |Again,Old(V.Old(D.Old(Q.Old(Evt.Old(P.Old(Bnd.New Bnd.Installed))))))=>Some(loop(v 3)(v 1)(v 2)(v 0)(v 4)(v 5))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(V.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(V.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:V.label|-_=>destruct x|x:D.label|-_=>destruct x|x:Q.label|-_=>destruct x|x:Evt.label|-_=>destruct x|x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:V.control|-_=>destruct x|x:D.control|-_=>destruct x|x:Q.control|-_=>destruct x|x:Evt.control|-_=>destruct x|x:RadixRAMBindings.control|-_=>destruct x|x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMBranch.control|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k|x:V.template|-_=>destruct x|x:ClosedTarget.op|-_=>destruct x end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(V.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old V.pos pos V.aux aux V.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)V.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Lemma bnd_rules x y:table(bnd x)(bnd y)=option_map(place bnd)(Bnd.table x y).
Proof. unfold bnd;rewrite inherited,V.inherited,D.inherited,Q.bnd_rules;destruct(Bnd.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Local Ltac word_proof k:=unfold word,V.word,D.word,Q.word,Bnd.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma v_word {A D0:Set} k(f:A->term label D0):sub_term f(rename Old(@V.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@Bnd.word A k))=word k. Proof. word_proof k. Qed.
Definition val {A:Set} r:=rename Old(@V.val A r).
Lemma v_val {A D0:Set} x(f:A->term label D0):sub_term f(rename Old(@V.val A x))=val x.
Proof. destruct x as[[[s a]e]|];[unfold val;change(sub_term f(rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate(RadixRAMTrie.Value s)))))[V.word a;V.word e]))=rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate(RadixRAMTrie.Value s)))))[V.word a;V.word e]));cbn[rename sub_term map];now rewrite !v_word|reflexivity]. Qed.
Lemma v_store {A D0:Set} t(f:A->term label D0):sub_term f(rename Old(@V.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Tip))))[V.val(Some(s,a,e))]))=
     rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Tip))))[V.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite v_val.
 - change(sub_term f(rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Pair))))[V.store l;V.store r]))=rename Old(node(V.Old(D.Old(Q.bnd(Bnd.gate RadixRAMTrie.Pair))))[V.store l;V.store r]));cbn[rename sub_term map];now rewrite L0,R'. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@Bnd.store A t))=store t.
Proof. rewrite <-(@v_store A D0 t f);unfold V.store,D.store,Q.store;rewrite !rename_twice;reflexivity. Qed.
Definition one {A:Set}(f:Q.fact(list bool))(tail:term label A):=match f with Q.Plain k p a=>node(Old(V.Old(D.Old(Q.New(Q.FPlain k)))))[word p;word a;tail]
 |Q.Bound p a b=>node(Old(V.Old(D.Old(Q.New Q.FBound))))[word p;word a;word b;tail]|Q.Foreign p a b=>node(Old(V.Old(D.Old(Q.New Q.FGlobal))))[word p;word a;word b;tail]
 |Q.Missing p=>node(Old(V.Old(D.Old(Q.New Q.FMissing))))[word p;tail]end.
Lemma v_one {A D0:Set} fact tail(f:A->term label D0):sub_term f(rename Old(@V.one A fact tail))=one fact(sub_term f(rename Old tail)).
Proof. destruct fact;cbn[V.one one rename sub_term map];now rewrite !v_word. Qed.
Lemma cons_fact {A:Set} f fs:@facts A(f::fs)=one f(facts fs).
Proof. destruct f;reflexivity. Qed.
Lemma inside_cons {A:Set} f fs:@V.facts A(f::fs)=V.one f(V.facts fs). Proof. destruct f;reflexivity. Qed.
Lemma v_facts {A D0:Set} fs(f:A->term label D0):sub_term f(rename Old(@V.facts A fs))=facts fs.
Proof. induction fs;[reflexivity|];now rewrite inside_cons,v_one,IHfs,cons_fact. Qed.
Definition socket {A:Set} d m c p tail(o:term label A):=equation(node(Old(V.New V.Selected))[m;c;p;node(Old(V.New(V.Info(V.shape d))))[word(V.first d);word(V.second d)];tail])o.
Lemma candidate {A:Set} w rs t file c f tail(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->number c=entries file->placed(map I.decoded rs)0(library_node file)->
 legitimate w(map I.decoded rs)(number c)f->exists d n,W.path pos table(enter(one f tail)(store t)(word c)o)n n(socket d(store t)(word c)(word(V.address f))tail o)/\
 V.width w d/\V.read_desc(number(V.address f))d=source(map I.decoded rs)(file_indices(map I.decoded rs)(number c))(number(V.address f))/\n<=145*w+245.
Proof. intros M U Size C Cap X[Wf[Good Valid]];destruct(@V.source_at bool w rs t file c f(var false)(var true)M U Size C Wf Cap X Good Valid)as(d&n&Trace&W&Law&Cost).
 pose proof(@W.transferred _ _ _ _ Old(fun i:bool=>if i then o else tail)V.pos pos V.table table(fun _=>eq_refl)inherited _ _ _ _ Trace)as G;
 cbn[V.enter V.outcome V.act V.selected V.value fst snd graft place rename sub_graph sub_term map]in G;rewrite v_one,!v_store,!v_word in G. exists d,n;split;[exact G|auto]. Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@V.copying unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)V.pos pos V.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !v_word in G. Qed.
Lemma store_value {A:Set} k db d(o:term label A):fits(length k)db->exists n,W.path pos table(keep(store db)(V.shape d)(word(V.first d))(word(V.second d))(word k)o)n n
 (equation(node(bnd(Bnd.New Bnd.Installed))[store(write k(pack d)db)])o)/\n<=3*length k+entry_fee(RadixRAMTrie.read k db)+8.
Proof. intros Fit;destruct d as[s a e];destruct(@Bnd.install unit k db(code_of s)a e(var tt)Fit)as[n[Trace Cost]].
 pose proof(@W.transferred _ _ _ _ bnd(fun _:unit=>o)Bnd.pos pos Bnd.table table(fun _=>eq_refl)bnd_rules _ _ _ _ Trace)as G;
 cbn[Bnd.put Bnd.installed graft place rename sub_graph sub_term map]in G;rewrite !bnd_word,!bnd_store in G;exists n;split;[exact G|exact Cost]. Qed.
Lemma publish {A:Set} w meaning db m c p d tail ps(o:term label A):represents w meaning db->length p=w->exists n,W.path pos table(socket d m c(word p)tail(node(New Save)[store db;indices ps;o]))n n
 (loop tail m c(store(write p(pack d)db))(indices(p::ps))o)/\n<=7*w+13.
Proof.
 intros M P0;destruct(@store_value A p db d(node(New Again)[m;c;tail;indices(p::ps);o])ltac:(rewrite P0;apply(shape_of M)))as[j[T C]].
 exists(1+((1+2*length p)+(1+(1+(j+1)))));split;[|pose proof(@fee w meaning db p M P0);lia].
 eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|].
 eapply W.link with(h:=keep(store db)(V.shape d)(word(V.first d))(word(V.second d))(word p)(node(New Again)[m;c;tail;indices(p::ps);o]));[apply W.one,W.firing;destruct d as[[]??];reflexivity|].
 eapply W.link;[exact T|apply W.one,W.firing;reflexivity]. Qed.
Lemma next {A:Set} f fs m c db ps(o:term label A):W.path pos table(loop(facts(f::fs))m c db ps o)1 1(enter(one f(facts fs))m c(node(New Save)[db;ps;o])).
Proof. rewrite cons_fact;apply W.one,W.firing;destruct f;reflexivity. Qed.
Definition meaning xs count:=source xs(file_indices xs count).
Theorem assemble {A:Set} w rs t file c fs:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length c=w->number c=entries file->placed(map I.decoded rs)0(library_node file)->
 Forall(legitimate w(map I.decoded rs)(number c))fs->forall db ps(o:term label A),represents w(meaning(map I.decoded rs)(number c))db->
 exists final n,W.path pos table(loop(facts fs)(store t)(word c)(store db)(indices ps)o)n n
 (built(store t)(word c)(store final)(indices(rev(map V.address fs)++ps))o)/\represents w(meaning(map I.decoded rs)(number c))final/\
 (forall k,length k=w->occupied k final<->In k(map V.address fs)\/occupied k db)/\n<=(length fs+1)*(152*w+259).
Proof.
 intros M U Size C Cap X;induction 1 as[|f fs Wf Ws IH];intros db ps o Db.
 - exists db,1;split;[apply W.one,W.firing;reflexivity|split;[exact Db|split;[intros;cbn;tauto|cbn[length];lia]]].
 - destruct(@candidate A w rs t file c f(facts fs)(node(New Save)[store db;indices ps;o])M U Size C Cap X Wf)as(d&i&Get&Wd&Law&Cost).
   assert(Wp:length(V.address f)=w)by(destruct Wf as[H _];destruct f;cbn[V.address Q.width]in *;tauto).
   set(p:=V.address f);fold p in Wp,Get,Law;destruct(@publish A w _ db(store t)(word c)p d(facts fs)ps o Db Wp)as[j[Put Pc]].
   destruct(IH(write p(pack d)db)(p::ps)o(@update w _ db p d Db Wp Wd Law))as(final&n&T&Out&Dom&Nc).
   exists final,(1+(i+(j+n)));split.
   + cbn[map rev];fold p;rewrite <-app_assoc;cbn[List.app];eapply W.link;[apply next|];eapply W.link;[exact Get|];eapply W.link;[exact Put|exact T].
   + split;[exact Out|split;[intros k K;rewrite Dom by assumption;rewrite(@presence w _ db p d k Db Wp K);cbn[map In];fold p;intuition congruence|cbn[length];lia]]. Qed.
Definition dir s:=Old(V.Old s).
Lemma dir_rules x y:table(dir x)(dir y)=option_map(place dir)(D.table x y).
Proof. unfold dir;rewrite inherited,V.inherited;destruct(D.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma dir_word {A D0:Set} k(f:A->term label D0):sub_term f(rename dir(@D.word A k))=word k. Proof. word_proof k. Qed.
Lemma dir_store {A D0:Set} t(f:A->term label D0):sub_term f(rename dir(@D.store A t))=store t.
Proof. rewrite <-(@v_store A D0 t f);unfold V.store;rewrite rename_twice;reflexivity. Qed.
Lemma dir_facts {A D0:Set} fs(f:A->term label D0):sub_term f(rename dir(@D.facts A fs))=facts fs.
Proof. rewrite <-(@v_facts A D0 fs f);unfold V.facts;rewrite rename_twice;reflexivity. Qed.
Definition expected_sites xs f:=rev(map(fun v=>match v with Q.Plain _ p _|Q.Bound p _ _|Q.Foreign p _ _|Q.Missing p=>p end)(Q.file_facts xs 0 f)).
Lemma sites_map qs:map number(rev(map V.address qs))=rev(map(fun v=>match v with Q.Plain _ p _|Q.Bound p _ _|Q.Foreign p _ _|Q.Missing p=>p end)(map Q.numeric qs)).
Proof. rewrite map_rev,!map_map;f_equal;apply map_ext;intros[];reflexivity. Qed.
Theorem source_directory {A:Set} w rs t file p(o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p=0->
 framed_region(map I.decoded rs)->placed(map I.decoded rs)0(library_node file)->scoped_file file=true->
 exists c db ps env h n,W.path pos table(start(store t)(word p)o)n n(ready(store t)(word c)(store db)(indices ps)(store env)(word h)o)/\
 length c=w/\number c=entries file/\represents w(meaning(map I.decoded rs)(entries file))db/\
 Forall(fun k=>length k=w)ps/\map number ps=expected_sites(map I.decoded rs)file/\
 (forall k,length k=w->occupied k db<->In k ps)/\n<=(nodes(library_node file)+1)*(334*w+575).
Proof.
 intros M U Size Wp P0 Frame X Scope;destruct(@D.directory unit w rs t file p(var tt)M U Size Wp P0 X)as(env&h&fs&c&i&Trace&Safe&Wh&Nh&Ws&Val&Wc&Count&Cost).
 pose proof(@W.transferred _ _ _ _ dir(fun _:unit=>node(New Open)[o])D.pos pos D.table table(fun _=>eq_refl)dir_rules _ _ _ _ Trace)as G;
 cbn[D.start D.initialized graft place rename sub_graph sub_term map]in G;rewrite !dir_word,!dir_store,dir_facts in G.
 assert(Rowset:Forall(legitimate w(map I.decoded rs)(number c))fs).
 { pose proof(@RadixRAMScopeFacts.file_agreement _ file Frame X)as Good;pose proof(@scoped_rows(map I.decoded rs)file Scope)as Guard;rewrite <-Val in Good,Guard.
   rewrite Forall_map in Good,Guard;rewrite !Forall_forall in Good,Guard,Ws|-*;intros f I0;unfold legitimate;rewrite Count;auto. }
 destruct(@assemble A w rs t file c fs M U Size Wc Count X Rowset Empty [](node(New Finish)[store env;word h;o])(@empty_bank w _))as(db&j&Assemble&Out&Dom&Cost2).
 rewrite app_nil_r in Assemble;set(ps:=rev(map V.address fs));fold ps in Assemble.
 exists c,db,ps,env,h,(i+(1+(j+1)));split;[eapply W.link;[exact G|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Assemble|apply W.one,W.firing;reflexivity]|split;[exact Wc|split;[exact Count|split;[now rewrite <-Count|split]]]].
 - unfold ps;apply Forall_rev;rewrite Forall_map;apply Forall_forall;intros f I0;apply(Forall_forall _ _)with(x:=f)in Ws;[destruct f;cbn[Q.width V.address]in *;tauto|exact I0].
 - split;[unfold ps,expected_sites;now rewrite sites_map,Val|split].
   + intros k W;rewrite Dom by assumption;unfold ps;rewrite <-in_rev;unfold occupied at 1;rewrite empty_read;split;[intros[Yes|[q Bad]];[exact Yes|discriminate]|auto].
   + pose proof(@file_count(map I.decoded rs)0 file)as Lim;rewrite <-Val,length_map in Lim;nia. Qed.
Definition controls:=[Loop;Save;Publish;Put;Again;Nil;Cons;Built;Open;Finish;Ready].
Definition labels:=map Old V.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,V.finite_signature|right;apply in_map];destruct c;cbn;tauto. Qed.
Print Assumptions source_directory.
Print Assumptions assemble.
Print Assumptions signature.
Print Assumptions finite_signature.
