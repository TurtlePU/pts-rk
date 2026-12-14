From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine.
From PTSrk.ExplicitPTS.research Require RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module P:=RadixRAMProof.
Definition binds k:=match k with P.Product|P.Lambda=>true|_=>false end.
Definition arg_of t:=match t with eVar n|eGlobal n|eSort n|eUse n=>n|_=>0 end.
Definition argument k n:=match k with P.LocalVar|P.GlobalVar|P.Universe|P.Use=>n|_=>0 end.
Inductive activity(T:Type):=Act(k:P.kind)(p a:T)|Push(p:T)|Pop.
Arguments Act {_}. Arguments Push {_}. Arguments Pop {_}.
Definition read(e:activity(list bool)):=match e with Act k p a=>Act k(number p)(argument k(number a))|Push p=>Push(number p)|Pop=>Pop end.
Definition width w(e:activity(list bool)):=match e with Act _ p a=>length p=w/\length a=w|Push p=>length p=w|Pop=>True end.
Record site:=Site{ offset:nat; syntax:RAMInput.node }.
Inductive plan:=Atom(h:site)|One(h:site)(a:plan)|Two(h:site)(a b:plan).
Definition root(t:plan):=match t with Atom h|One h _|Two h _ _=>h end.
Definition pc h:=P.classify(top(syntax h)).
Definition action h:=Act(pc h)(offset h)(arg_of(top(syntax h))).
Definition keys xs h:=map(child xs(offset h))(P.offsets(pc h)).
Fixpoint covers xs t:=placed xs(offset(root t))(syntax(root t))/\
 match t with Atom h=>keys xs h=[]|One h l=>keys xs h=[offset(root l)]/\covers xs l|Two h l r=>keys xs h=[offset(root l);offset(root r)]/\covers xs l/\covers xs r end.
Fixpoint size_ t:=match t with Atom _=>1|One _ a=>S(size_ a)|Two _ a b=>S(size_ a+size_ b)end.
Fixpoint events t:list(activity nat):=match t with Atom h=>[action h]|One h a=>events a++[action h]
 |Two h a b=>events a++if binds(pc h)then Push(offset(root a))::events b++[Pop;action h] else events b++[action h]end.
Fixpoint code_plan xs p c:=let h:=Site p(proof_node c)in let f:=child xs p in match c with
 |product_code a b=>Two h(code_plan xs(f 0)a)(code_plan xs(f 1)b)
 |lambda_code a _ b=>Two h(code_plan xs(f 0)a)(code_plan xs(f 2)b)
 |application_code _ _ a b=>Two h(code_plan xs(f 2)a)(code_plan xs(f 3)b)
 |cast_code a b _ _=>Two h(code_plan xs(f 0)a)(code_plan xs(f 1)b)
 |use_code _ a=>One h(code_plan xs(f 0)a)|_=>Atom h end.
Fixpoint file_plan xs p f:=let h:=Site p(library_node f)in match f with empty_lib=>Atom h|next_entry older c T=>Two h(file_plan xs(child xs p 0)older)(code_plan xs(child xs p 1)c)end.
Lemma code_root xs p c:root(code_plan xs p c)=Site p(proof_node c).
Proof. destruct c;reflexivity. Qed.
Lemma file_root xs p f:root(file_plan xs p f)=Site p(library_node f).
Proof. destruct f;reflexivity. Qed.
Lemma code_cover xs c:forall p,placed xs p(proof_node c)->covers xs(code_plan xs p c).
Proof. induction c;intros p X;try destruct name;cbn [code_plan covers root]in *;repeat rewrite code_root;cbn [offset syntax];split;[exact X|..].
 all:try assumption;try reflexivity.
 all:split;[reflexivity|];first[apply IHc|split;[apply IHc1|apply IHc2]].
 all:eapply located_child;[exact X|reflexivity]. Qed.
Lemma file_cover xs f:forall p,placed xs p(library_node f)->covers xs(file_plan xs p f).
Proof. induction f;intros p X;cbn[file_plan covers root];rewrite ?file_root,?code_root;cbn[offset syntax];split;[exact X|..];try reflexivity.
 all:try assumption. split;[reflexivity|split;[apply IHf|apply code_cover]]. all:eapply located_child;[exact X|reflexivity]. Qed.
Lemma code_count xs c:forall p,size_(code_plan xs p c)<=nodes(proof_node c).
Proof. induction c;intro p;try destruct name;cbn[code_plan size_ nodes proof_node];
 repeat match goal with IH:forall p,size_(code_plan _ p ?x)<=_|-context[size_(code_plan _ ?k ?x)]=>specialize(IH k) end;lia. Qed.
Lemma file_count xs f:forall p,size_(file_plan xs p f)<=nodes(library_node f).
Proof. induction f;intro p;cbn[file_plan size_ nodes library_node];[lia|];specialize(IHf(child xs p 0));pose proof(code_count xs proof(child xs p 1));lia. Qed.
Inductive control:Set:=Empty|Action(k:P.kind)|Enter|Leave|Decode|Fields(k:P.kind)|Next(k:P.kind)|Second(k:P.kind)|Copied|Then|BindLeft|Emitted.
Inductive label:Set:=Old(s:P.label)|New(c:control).
Definition use s:=Old(P.New s).
Definition field s:=Old(P.nfield s).
Definition row c:=Old(P.row c).
Definition pos k:=match k with Old s=>P.pos s|New Empty|New(Action _)|New Enter|New Leave|New Emitted=>true|_=>false end.
Definition aux k:=match k with Old s=>P.aux s|New Empty=>0|New Leave=>1|New Decode|New Enter|New Then|New Emitted=>2
 |New(Action _)|New BindLeft=>3|New Copied=>4|New(Fields _)=>5|New(Next _)=>6|New(Second _)=>7 end.
Definition word {A:Set} k:=rename Old(@P.word A k).
Definition store {A:Set} t:=rename Old(@P.store A t).
Fixpoint fields {A:Set} xs:term label A:=match xs with []=>node(field RadixRAMLocal.FieldsNil)[]|k::rs=>node(field RadixRAMLocal.FieldsCons)[word k;fields rs]end.
Fixpoint tape {A:Set}(xs:list(activity(list bool)))(tail:term label A):term label A:=match xs with []=>tail|Act k p a::es=>node(New(Action k))[word p;word a;tape es tail]
 |Push p::es=>node(New Enter)[word p;tape es tail]|Pop::es=>node(New Leave)[tape es tail]end.
Lemma tape_app {A:Set} es ds(tail:term label A):tape(es++ds)tail=tape es(tape ds tail).
Proof. induction es as[|e es IH];[reflexivity|destruct e;cbn[tape List.app];now rewrite IH]. Qed.
Definition visit {A:Set} m p tail(o:term label A):=equation p(node(row Rows.Copy)[node(use P.Save)[m;node(New Decode)[tail;o]]]).
Definition emitted {A:Set} m tail(o:term label A):=equation(node(New Emitted)[m;tail])o.
Definition start_two {A:Set} k m p a l r tail(o:term label A):=let last:=node(New(Action k))[p;a;tail]in
 if binds k then equation l(node(row Rows.Copy)[node(New Copied)[m;r;last;o]])else visit m r last(node(New Then)[l;o]).
Definition fresh_rules p c:option(graph label nat):=let v:=@var label nat in match c,p with
 |Decode,Old(P.New(P.Root k))=>Some(equation(v 3)(node(New(Fields k))[(v 0);(v 1);(v 2);(v 4);(v 5)]))
 |Fields k,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil)))))))))))))))=>Some(emitted(v 0)(node(New(Action k))[(v 1);(v 2);(v 3)])(v 4))
 |Fields k,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons)))))))))))))))=>Some(equation(v 1)(node(New(Next k))[(v 2);(v 3);(v 4);(v 0);(v 5);(v 6)]))
 |Next k,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil)))))))))))))))=>Some(visit(v 0)(v 3)(node(New(Action k))[(v 1);(v 2);(v 4)])(v 5))
 |Next k,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsCons)))))))))))))))=>Some(equation(v 1)(node(New(Second k))[(v 2);(v 3);(v 4);(v 5);(v 0);(v 6);(v 7)]))
 |Second k,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.New RadixRAMLocal.FieldsNil)))))))))))))))=>Some(start_two k(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6))
 |Copied,Old(P.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.New Rows.Copied))))))))))))))))))))))))))=>Some(visit(v 2)(v 3)(node(New Leave)[(v 4)])(node(New BindLeft)[(v 0);(v 1);(v 5)]))
 |BindLeft,New Emitted=>Some(visit(v 0)(v 2)(node(New Enter)[(v 3);(v 1)])(v 4))
 |Then,New Emitted=>Some(visit(v 0)(v 2)(v 1)(v 3))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(P.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(P.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;repeat match goal with
 |x:P.label|-_=>destruct x|x:RadixRAMBindings.label|-_=>destruct x|x:RadixRAMCast.label|-_=>destruct x|x:RadixRAMMark.label|-_=>destruct x|x:RadixRAMBranch.label|-_=>destruct x|x:RadixRAMContract.label|-_=>destruct x|x:RadixRAMSubstitute.label|-_=>destruct x|x:RadixRAMPrefix.label|-_=>destruct x|x:RadixRAMToken.label|-_=>destruct x|x:RadixRAMIndex.label|-_=>destruct x|x:RadixRAMCursor.label|-_=>destruct x
 |x:RadixRAMArithmetic.label|-_=>destruct x|x:RadixRAMPaths.label|-_=>destruct x|x:RadixRAMLiteral.label|-_=>destruct x|x:RadixRAMLocal.label|-_=>destruct x|x:RadixRAMChild.label|-_=>destruct x
 |x:RadixRAMBuild.label|-_=>destruct x|x:RadixRAMTrie.label|-_=>destruct x|x:I.label|-_=>destruct x|x:X.label|-_=>destruct x|x:B.label|-_=>destruct x|x:T.label|-_=>destruct x
 |x:S.label|-_=>destruct x|x:S.F.label|-_=>destruct x|x:Bits.label|-_=>destruct x|x:Rows.label|-_=>destruct x|x:Rows.local|-_=>destruct x
 |x:P.control|-_=>destruct x|x:RadixRAMLocal.control|-_=>destruct x|x:RadixRAMTrie.control|-_=>destruct x|x:RadixRAMArithmetic.control|-_=>destruct x|x:Bits.op|-_=>destruct x|x:RadixRAMSubstitute.control|-_=>destruct x|x:RadixRAMCursor.control|-_=>destruct x|x:RadixRAMChild.control|-_=>destruct x|x:RadixRAMBuild.control|-_=>destruct x|x:control|-_=>destruct x end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:P.kind|-_=>destruct k|k:Datatypes.comparison|-_=>destruct k end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(P.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old P.pos pos P.aux aux P.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)P.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.







Local Ltac word_proof k:=unfold word,P.word,RadixRAMBindings.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma sub_word {A D:Set} k(f:A->term label D):sub_term f(rename Old(@P.word A k))=word k. Proof. word_proof k. Qed.
Lemma sub_val {A D:Set} r(f:A->term label D):sub_term f(rename Old(@P.val A r))=rename Old(@P.val D r).
Proof. destruct r as[[[s a]e]|];[change(sub_term f(rename Old(node(P.gate(RadixRAMTrie.Value s))[P.word a;P.word e]))=rename Old(node(P.gate(RadixRAMTrie.Value s))[P.word a;P.word e]));cbn[rename sub_term map];now rewrite !sub_word|reflexivity]. Qed.
Lemma sub_store {A D:Set} t(f:A->term label D):sub_term f(rename Old(@P.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L r R'];[reflexivity| |].
 - change(sub_term f(rename Old(node(P.gate RadixRAMTrie.Tip)[P.val(Some(s,a,e))]))=
    rename Old(node(P.gate RadixRAMTrie.Tip)[P.val(Some(s,a,e))]));cbn[rename sub_term map];now rewrite sub_val.
 - change(sub_term f(rename Old(node(P.gate RadixRAMTrie.Pair)[P.store l;P.store r]))=
    rename Old(node(P.gate RadixRAMTrie.Pair)[P.store l;P.store r]));cbn[rename sub_term map];now rewrite L,R'. Qed.
Lemma sub_fields {A D:Set} ls(f:A->term label D):sub_term f(rename Old(@P.fields A ls))=fields ls.
Proof. induction ls;cbn[P.fields fields rename sub_term map];now rewrite ?IHls,?sub_word. Qed.
Lemma copy {A:Set} k(o:term label A):W.path pos table(equation(word k)(node(row Rows.Copy)[o]))(1+2*length k)(1+2*length k)(equation(node(row Rows.Copied)[word k;word k])o).
Proof. pose proof(@P.copy unit k(var tt))as P0;pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>o)P.pos pos P.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G;
 cbn[graft place rename sub_graph sub_term map]in G;now rewrite !sub_word in G. Qed.
Definition routed {A:Set} k m p a fs tail(o:term label A):=equation(node(use(P.Root k))[m;p;a;fs])(node(New Decode)[tail;o]).
Lemma head {A:Set} w rs t h p(tail o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->number p=offset h->placed(map I.decoded rs)(offset h)(syntax h)->
 exists a ws d,W.path pos table(visit(store t)(word p)tail o)d d(routed(pc h)(store t)(word p)(word a)(fields ws)tail o)/\
 width w(Act(pc h)p a)/\read(Act(pc h)p a)=action h/\Forall(fun v=>length v=w)ws/\map number ws=keys(map I.decoded rs)h/\d<=100*w+170.
Proof. intros M U Size Pp N H;destruct(@P.proof_site unit w rs t p(syntax h)(var tt) M U Size Pp ltac:(now rewrite N))as[a[ws[d[P0[W[Arg[V[Ks C]]]]]]]].
 pose proof(@W.transferred _ _ _ _ Old(fun _:unit=>node(New Decode)[tail;o])P.pos pos P.table table(fun _=>eq_refl)inherited _ _ _ _ P0)as G.
 cbn[P.start P.result graft place rename sub_graph sub_term map]in G;rewrite !sub_word,!sub_store,sub_fields in G.
 exists a,ws,d;split;[exact G|split;[split;assumption|split;[|split;[exact V|split;[unfold keys,pc;now rewrite <-N|exact C]]]]].
 unfold action,read,pc;rewrite N;f_equal;destruct(top(syntax h));cbn[P.classify arg_of argument];try reflexivity;apply Arg;tauto. Qed.
Lemma no_child {A:Set} k(m p a tl o:term label A):W.path pos table(routed k m p a(fields[])tl o)2 2(emitted m(node(New(Action k))[p;a;tl])o).
Proof. eapply W.step with(v:=1);[apply W.firing;reflexivity|apply W.one,W.firing;reflexivity]. Qed.
Lemma one_child {A:Set} k m p a l(tl o:term label A):W.path pos table(routed k m p a(fields[l])tl o)3 3(visit m(word l)(node(New(Action k))[p;a;tl])o).
Proof. do 2(eapply W.step with(v:=1);[apply W.firing;reflexivity|]);apply W.one,W.firing;reflexivity. Qed.
Lemma two_children {A:Set} k m p a l r(tl o:term label A):W.path pos table(routed k m p a(fields[l;r])tl o)4 4(start_two k m p a(word l)(word r)tl o).
Proof. do 3(eapply W.step with(v:=1);[apply W.firing;reflexivity|]);apply W.one,W.firing;destruct k;reflexivity. Qed.
Local Ltac consent := repeat match goal with F:Forall _ (_::_)|-_=>inversion F;subst;clear F end.
Theorem schedule {A:Set} w rs t:RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->
 forall y p(tl o:term label A),length p=w->number p=offset(root y)->covers(map I.decoded rs)y->
 exists es n,W.path pos table(visit(store t)(word p)tl o)n n(emitted(store t)(tape es tl)o)/\
 Forall(width w)es/\map read es=events y/\n<=size_ y*(105*w+181).
Proof.
 intros M U Size;induction y as[h|h l IH|h l IH r JH];intros p tl o Pp N [Hx Params];
 destruct(@head A w rs t h p tl o M U Size Pp N Hx)as[a[ws[d[H[W[Law[Ws[Ks C]]]]]]]];set(own:=Act(pc h)p a)in *.
 - cbn[covers]in Params;rewrite Params in Ks;destruct ws;try discriminate;exists[own],(d+2);split;[eapply W.link;[exact H|apply no_child]|split;[constructor;[exact W|constructor]|split;[cbn[map events];now rewrite Law|cbn[size_];lia]]].
 - cbn[covers]in Params;destruct Params as[Es Cl];rewrite Es in Ks;destruct ws as[|q[|junk more]];try discriminate;injection Ks as Nq;consent.
   destruct(IH q(tape[own]tl)o ltac:(assumption)Nq Cl)as[es[n[Run[Safe[Val Cost]]]]];exists(es++[own]),(d+(3+n));split.
   + rewrite tape_app;eapply W.link;[exact H|];eapply W.link;[apply one_child|exact Run].
   + split;[apply Forall_app;split;[exact Safe|constructor;[exact W|constructor]]|split;[rewrite map_app,Val;cbn[events map];now rewrite Law|cbn[size_];lia]].
 - cbn[covers]in Params;destruct Params as[Es[Cl Cr]];rewrite Es in Ks;destruct ws as[|q[|s[|junk more]]];try discriminate;injection Ks as Nq Ns;consent.
   set(last:=tape[own]tl);destruct(binds(pc h))eqn:Kind.
   + destruct(JH s(node(New Leave)[last])(node(New BindLeft)[word q;word q;o])ltac:(assumption)Ns Cr)as[zs[j[Right[Zsafe[Ztext Zcost]]]]].
     destruct(IH q(node(New Enter)[word q;tape zs(node(New Leave)[last])])o ltac:(assumption)Nq Cl)as[ls[i[Left[Lsafe[Ltext Lcost]]]]].
     exists(ls++Push q::zs++[Pop;own]),(d+(4+((1+2*length q)+(1+(j+(1+i))))));split.
     * rewrite tape_app;cbn[tape];rewrite tape_app;eapply W.link;[exact H|];eapply W.link;[apply two_children|];unfold start_two;rewrite Kind.
       eapply W.link;[apply copy|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Right|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Left].
     * split;[apply Forall_app;split;[exact Lsafe|constructor;[assumption|apply Forall_app;split;[exact Zsafe|constructor;[exact I|constructor;[exact W|constructor]]]]]|split].
       -- cbn[events];rewrite Kind,map_app,Ltext;cbn[map read];rewrite Nq,map_app,Ztext;cbn[map];now rewrite Law.
       -- cbn[size_];lia.
   + destruct(JH s last(node(New Then)[word q;o])ltac:(assumption)Ns Cr)as[zs[j[Right[Zsafe[Ztext Zcost]]]]].
     destruct(IH q(tape zs last)o ltac:(assumption)Nq Cl)as[ls[i[Left[Lsafe[Ltext Lcost]]]]].
     exists(ls++zs++[own]),(d+(4+(j+(1+i))));split.
     * rewrite !tape_app;eapply W.link;[exact H|];eapply W.link;[apply two_children|];unfold start_two;rewrite Kind;eapply W.link;[exact Right|];eapply W.link;[apply W.one,W.firing;reflexivity|exact Left].
     * split;[rewrite !Forall_app;repeat split;try assumption;constructor;[exact W|constructor]|split].
       -- cbn[events];rewrite Kind,!map_app,Ltext,Ztext;cbn[map];now rewrite Law.
       -- cbn[size_];lia. Qed.
Theorem file_schedule {A:Set} w rs t f p(tl o:term label A):RadixRAMBuild.registered w rs t->Forall(I.uniform w)rs->length rs<2^w->length p=w->
 placed(map I.decoded rs)(number p)(library_node f)->exists es n,W.path pos table(visit(store t)(word p)tl o)n n(emitted(store t)(tape es tl)o)/\
 Forall(width w)es/\map read es=events(file_plan(map I.decoded rs)(number p)f)/\n<=nodes(library_node f)*(105*w+181).
Proof. intros M U Size Pp H;set(y:=file_plan(map I.decoded rs)(number p)f);destruct(@schedule A w rs t M U Size y p tl o Pp ltac:(unfold y;rewrite file_root;reflexivity) (@file_cover _ f _ H))as[es[n[R[W[E C]]]]];exists es,n;split;[exact R|split;[exact W|split;[exact E|]]].
 eapply Nat.le_trans;[exact C|apply Nat.mul_le_mono_r,file_count]. Qed.
Definition controls:=[Empty;Enter;Leave;Decode;Copied;Then;BindLeft;Emitted]++flat_map(fun k=>[Action k;Fields k;Next k;Second k])P.kinds.
Definition labels:=map Old P.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,P.finite_signature|right;apply in_map];destruct c;try destruct k;cbn;tauto. Qed.
Print Assumptions schedule.
Print Assumptions file_schedule.
Print Assumptions signature.
Print Assumptions finite_signature.
