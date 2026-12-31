From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion
 RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative RAMFrameLanes RecordRequests CompactRecords RAMPlacement RAMLayout CompactMachine CompactScope ParallelJudgments PhysicalHeads FileBindings.
From PTSrk.ExplicitPTS.research Require RadixRAMPreparedFacts RadixRAMRankEval RadixRAMRankAccess RadixRAMRankWords RadixRAMHeads RadixRAMSourceBank RadixRAMSource RadixRAMStatements RadixRAMScopeRun RadixRAMScopeFacts RadixRAMEvents RadixRAMProof RadixRAMBindings RadixRAMCast RadixRAMMark RadixRAMBranch RadixRAMContract RadixRAMSubstitute RadixRAMPrefix RadixRAMToken RadixRAMIndex RadixRAMCursor RadixRAMArithmetic RadixRAMPaths RadixRAMLiteral RadixRAMLocal RadixRAMChild RadixRAMBuild RadixRAMTrie RadixBackendWire.
Import RadixRAMTrie RadixRAMTrie.I ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
From PTSrk.ExplicitPTS Require Import RAMParents RAMFileLayout RAMLayout RAMPlacement.
Inductive control:Set:=Open|Extent(m:bool)|Heads(m:bool)|Source(m:bool)|Ready(m:bool).
Inductive label:Set:=Old(s:RadixRAMRankEval.label)|New(c:control).
Definition hlib s:=Old(RadixRAMRankEval.Old(RadixRAMRankAccess.headlib s)).
Definition blib s:=hlib(RadixRAMHeads.Old s).
Definition qlib s:=blib(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old s))).
Definition zlib s:=qlib(RadixRAMScopeRun.src s).
Definition bnd s:=Old(RadixRAMRankEval.bnd s).
Definition gate x:=bnd(RadixRAMBindings.gate x).
Definition word {A:Set} x:=rename zlib(@RadixRAMBuild.word A x).
Definition store {A:Set} t:=rename bnd(@RadixRAMBindings.store A t).
Definition val {A:Set} x:=rename bnd(@RadixRAMBindings.val A x).
Definition marks {A:Set} nr:=rename zlib(@RadixRAMBuild.marks A nr).
Definition indices {A:Set} ps:=rename blib(@RadixRAMSourceBank.indices A ps).
Definition pos k:=match k with Old s=>RadixRAMRankEval.pos s|New(Ready _)=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixRAMRankEval.aux s|New Open=>1|New(Extent _)|New(Heads _)=>3|New(Source _)=>4|New(Ready _)=>9 end.
Definition heads {A:Set} m extent(o:term label A):=equation extent(node(hlib(RadixRAMHeads.New RadixRAMHeads.Pred))[node(hlib(RadixRAMHeads.New(RadixRAMHeads.Advance RadixRAMHeads.Other)))[m;node(gate RadixRAMTrie.Nil)[];word[];o]]).
Definition sources {A:Set} m zero(o:term label A):=equation zero(node(zlib(RadixRAMBuild.New RadixRAMBuild.Zero))[node(qlib(RadixRAMScopeRun.New RadixRAMScopeRun.Prepare))[m;node(blib(RadixRAMSourceBank.dir(RadixRAMStatements.New RadixRAMStatements.Open)))[node(blib(RadixRAMSourceBank.New RadixRAMSourceBank.Open))[o]]]]).
Definition ready {A:Set} mode m c src ps env h db marks a(o:term label A):=equation(node(New(Ready mode))[m;c;src;ps;env;h;db;marks;a])o.
Definition fresh_rules x c:option(graph label nat):=let v:=@var label nat in match c,x with
 |Open,Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.New(RadixRAMBuild.Directory m)))))))))))))))))))))))))))=>Some(equation(v 1)(node(zlib(RadixRAMBuild.New RadixRAMBuild.Zero))[node(New(Extent m))[v 0;v 2;v 3]]))
 |Open,Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.Old(RadixRAMTrie.Old(I.Old(X.Old(B.Old(T.Old(S.Old(S.F.Old(Bits.Old(Rows.Old(R.Data E))))))))))))))))))))))))))))))))))))=>Some(equation(node(zlib(RadixRAMBuild.hd E))[])(v 0))
 |Extent m,Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.Old(RadixRAMSource.Old(RadixRAMStatements.Old(RadixRAMScopeRun.Old(RadixRAMEvents.Old(RadixRAMProof.Old(RadixRAMBindings.Old(RadixRAMCast.Old(RadixRAMMark.Old(RadixRAMBranch.Old(RadixRAMContract.Old(RadixRAMSubstitute.Old(RadixRAMPrefix.Old(RadixRAMToken.Old(RadixRAMIndex.Old(RadixRAMCursor.Old(RadixRAMArithmetic.Old(RadixRAMPaths.Old(RadixRAMLiteral.Old(RadixRAMLocal.Old(RadixRAMChild.Old(RadixRAMBuild.New RadixRAMBuild.Zeroed))))))))))))))))))))))))))=>Some(heads(v 2)(v 0)(node(New(Heads m))[v 1;v 3;v 4]))
 |Heads m,Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.New(RadixRAMHeads.Built k)))))=>Some(sources(v 0)(v 3)(node(New(Source m))[v 1;v 4;v 2;v 5]))
 |Source m,Old(RadixRAMRankEval.Old(RadixRAMRankAccess.Old(RadixRAMRankWords.Old(RadixRAMHeads.Old(RadixRAMSourceBank.New RadixRAMSourceBank.Ready)))))=>Some(ready m(v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8)(v 9))
 |_,_=>None end.
Definition table p n:=match n with Old s=>match p with Old q=>option_map(place Old)(RadixRAMRankEval.table q s)|_=>None end|New c=>fresh_rules p c end.
Lemma inherited p n:table(Old p)(Old n)=option_map(place Old)(RadixRAMRankEval.table p n). Proof. reflexivity. Qed.
Definition tested p c:=match fresh_rules p c with None=>true|Some g=>
 pos p &&negb(pos(New c))&&conserved(free_names g)(seq 0(aux p+aux(New c)))&&bound_ok g&&graph_arity aux g&&(size g<=?20)end.
Lemma local_rows p c:tested p c=true.
Proof. destruct c,p;try reflexivity;repeat match goal with
 |x:RadixRAMRankEval.label|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.label|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.label|-_=>destruct x;try reflexivity|x:RadixRAMHeads.label|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.label|-_=>destruct x;try reflexivity|x:RadixRAMSource.label|-_=>destruct x;try reflexivity|x:RadixRAMStatements.label|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.label|-_=>destruct x;try reflexivity|x:RadixRAMEvents.label|-_=>destruct x;try reflexivity|x:RadixRAMProof.label|-_=>destruct x;try reflexivity|x:RadixRAMBindings.label|-_=>destruct x;try reflexivity|x:RadixRAMCast.label|-_=>destruct x;try reflexivity|x:RadixRAMMark.label|-_=>destruct x;try reflexivity|x:RadixRAMBranch.label|-_=>destruct x;try reflexivity|x:RadixRAMContract.label|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.label|-_=>destruct x;try reflexivity|x:RadixRAMPrefix.label|-_=>destruct x;try reflexivity|x:RadixRAMToken.label|-_=>destruct x;try reflexivity|x:RadixRAMIndex.label|-_=>destruct x;try reflexivity|x:RadixRAMCursor.label|-_=>destruct x;try reflexivity
 |x:RadixRAMArithmetic.label|-_=>destruct x;try reflexivity|x:RadixRAMPaths.label|-_=>destruct x;try reflexivity|x:RadixRAMLiteral.label|-_=>destruct x;try reflexivity|x:RadixRAMLocal.label|-_=>destruct x;try reflexivity|x:RadixRAMChild.label|-_=>destruct x;try reflexivity
 |x:RadixRAMBuild.label|-_=>destruct x;try reflexivity|x:RadixRAMTrie.label|-_=>destruct x;try reflexivity|x:I.label|-_=>destruct x;try reflexivity|x:X.label|-_=>destruct x;try reflexivity|x:B.label|-_=>destruct x;try reflexivity|x:T.label|-_=>destruct x;try reflexivity
 |x:S.label|-_=>destruct x;try reflexivity|x:S.F.label|-_=>destruct x;try reflexivity|x:Bits.label|-_=>destruct x;try reflexivity|x:Rows.label|-_=>destruct x;try reflexivity|x:Rows.local|-_=>destruct x;try reflexivity
 |x:RadixRAMRankEval.control|-_=>destruct x;try reflexivity|x:RadixRAMRankAccess.control|-_=>destruct x;try reflexivity|x:RadixRAMRankWords.control|-_=>destruct x;try reflexivity|x:RadixRAMHeads.control|-_=>destruct x;try reflexivity|x:RadixRAMSourceBank.control|-_=>destruct x;try reflexivity|x:RadixRAMSource.control|-_=>destruct x;try reflexivity|x:RadixRAMStatements.control|-_=>destruct x;try reflexivity|x:RadixRAMScopeRun.control|-_=>destruct x;try reflexivity|x:RadixRAMEvents.control|-_=>destruct x;try reflexivity|x:RadixRAMBindings.control|-_=>destruct x;try reflexivity|x:RadixRAMProof.control|-_=>destruct x;try reflexivity|x:RadixRAMLocal.control|-_=>destruct x;try reflexivity|x:RadixRAMTrie.control|-_=>destruct x;try reflexivity|x:RadixRAMArithmetic.control|-_=>destruct x;try reflexivity|x:Bits.op|-_=>destruct x;try reflexivity|x:RadixRAMBranch.control|-_=>destruct x;try reflexivity|x:RadixRAMSubstitute.control|-_=>destruct x;try reflexivity|x:RadixRAMCursor.control|-_=>destruct x;try reflexivity|x:RadixRAMChild.control|-_=>destruct x;try reflexivity|x:RadixRAMBuild.control|-_=>destruct x;try reflexivity|x:control|-_=>destruct x;try reflexivity end;try reflexivity;repeat match goal with b:bool|-_=>destruct b|k:RadixRAMProof.kind|-_=>destruct k|h:NetWords.head|-_=>destruct h|k:RadixRAMHeads.kind|-_=>destruct k|x:R.symbol|-_=>destruct x;try reflexivity|k:Datatypes.comparison|-_=>destruct k|x:RadixRAMSource.template|-_=>destruct x;try reflexivity|x:ClosedTarget.op|-_=>destruct x;try reflexivity end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 20.
Proof. intros p n g Q;destruct n as[s|c].
 - destruct p as[p|p];[|discriminate];rewrite inherited in Q;destruct(RadixRAMRankEval.table p s)as[z|]eqn:R0;try discriminate;inversion Q;subst.
   eapply (embedded Old RadixRAMRankEval.pos pos RadixRAMRankEval.aux aux RadixRAMRankEval.table 20 p s z(fun _=>eq_refl)(fun _=>eq_refl)RadixRAMRankEval.signature R0).
 - change(fresh_rules p c=Some g)in Q;pose proof(local_rows p c)as H;unfold tested in H;rewrite Q,!andb_true_iff,negb_true_iff,Nat.leb_le in H;
   destruct H as [[[[[P N] F0] Z] A] L];repeat split;auto using conservation,internal_ok;lia.
Qed.








Definition controls:=[Open;Extent false;Extent true;Heads false;Heads true;Source false;Source true;Ready false;Ready true].
Definition labels:=map Old RadixRAMRankEval.labels++map New controls.
Lemma finite_signature k:In k labels.
Proof. unfold labels;apply in_or_app;destruct k as[s|c];[left;apply in_map,RadixRAMRankEval.finite_signature|right;apply in_map];destruct c;try destruct m;cbn;tauto. Qed.

Lemma head_rules x y:table(hlib x)(hlib y)=option_map(place hlib)(RadixRAMHeads.table x y).
Proof. unfold hlib;rewrite inherited,RadixRAMRankEval.inherited,RadixRAMRankAccess.head_rules;destruct(RadixRAMHeads.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma bank_rules x y:table(blib x)(blib y)=option_map(place blib)(RadixRAMSourceBank.table x y).
Proof. unfold blib;rewrite head_rules,RadixRAMHeads.inherited;destruct(RadixRAMSourceBank.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma scope_rules x y:table(qlib x)(qlib y)=option_map(place qlib)(RadixRAMScopeRun.table x y).
Proof. unfold qlib;rewrite bank_rules,RadixRAMSourceBank.inherited,RadixRAMSource.inherited,RadixRAMStatements.inherited;destruct(RadixRAMScopeRun.table x y);[|reflexivity];cbn[option_map];now rewrite !place_twice. Qed.
Lemma build_rules x y:table(zlib x)(zlib y)=option_map(place zlib)(RadixRAMBuild.table x y).
Proof. unfold zlib;rewrite scope_rules,RadixRAMScopeRun.source_rules;destruct(RadixRAMBuild.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Local Ltac word_proof k:=unfold word,RadixRAMHeads.word,RadixRAMSourceBank.word,RadixRAMSource.word,RadixRAMStatements.word,RadixRAMScopeRun.word,RadixRAMBindings.word,RadixRAMBuild.word,RadixRAMTrie.word;
 let IH:=fresh in induction k as[|a k IH];cbn[stream datum rename sub_term map];try rewrite IH;reflexivity.
Lemma bnd_word {A D0:Set} k(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.word A k))=word k. Proof. word_proof k. Qed.
Lemma bnd_lift {A:Set} k:rename bnd(@RadixRAMBindings.word A k)=word k. Proof. word_proof k. Qed.
Lemma z_word {A D0:Set} k(f:A->term label D0):sub_term f(rename zlib(@RadixRAMBuild.word A k))=word k. Proof. word_proof k. Qed.
Lemma h_word {A D0:Set} k(f:A->term label D0):sub_term f(rename hlib(@RadixRAMHeads.word A k))=word k. Proof. word_proof k. Qed.
Lemma b_word {A D0:Set} k(f:A->term label D0):sub_term f(rename blib(@RadixRAMSourceBank.word A k))=word k. Proof. word_proof k. Qed.
Lemma b_lift {A:Set} k:rename blib(@RadixRAMSourceBank.word A k)=word k. Proof. word_proof k. Qed.
Lemma bnd_val {A D0:Set} x(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.val A x))=val x.
Proof. unfold val;destruct x as[[[s a]e]|];[change(sub_term f(rename bnd(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]))=rename bnd(node(RadixRAMBindings.gate(RadixRAMTrie.Value s))[RadixRAMBindings.word a;RadixRAMBindings.word e]));cbn[rename sub_term map];now rewrite !bnd_word,!bnd_lift|reflexivity]. Qed.
Lemma bnd_store {A D0:Set} t(f:A->term label D0):sub_term f(rename bnd(@RadixRAMBindings.store A t))=store t.
Proof. unfold store;induction t as[|[[s a]e]|l L0 r R'];[reflexivity| |].
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Tip)[RadixRAMBindings.val(Some(s,a,e))]))=node(gate RadixRAMTrie.Tip)[val(Some(s,a,e))]);cbn[rename sub_term map];now rewrite bnd_val.
 - change(sub_term f(rename bnd(node(RadixRAMBindings.gate RadixRAMTrie.Pair)[RadixRAMBindings.store l;RadixRAMBindings.store r]))=node(gate RadixRAMTrie.Pair)[rename bnd(RadixRAMBindings.store l);rename bnd(RadixRAMBindings.store r)]);cbn[rename sub_term map];now rewrite L0,R'. Qed.

Lemma z_store {A D0:Set} t(f:A->term label D0):sub_term f(rename zlib(@RadixRAMBuild.store A t))=store t.
Proof. rewrite <-(@bnd_store A D0 t f);unfold RadixRAMBuild.store,RadixRAMBindings.store;rewrite !rename_twice;reflexivity. Qed.
Lemma h_store {A D0:Set} t(f:A->term label D0):sub_term f(rename hlib(@RadixRAMHeads.store A t))=store t.
Proof. rewrite <-(@bnd_store A D0 t f);unfold RadixRAMHeads.store,RadixRAMSourceBank.store,RadixRAMSource.store,RadixRAMStatements.store,RadixRAMScopeRun.store;rewrite !rename_twice;reflexivity. Qed.
Lemma b_store {A D0:Set} t(f:A->term label D0):sub_term f(rename blib(@RadixRAMSourceBank.store A t))=store t.
Proof. rewrite <-(@bnd_store A D0 t f);unfold RadixRAMSourceBank.store,RadixRAMSource.store,RadixRAMStatements.store,RadixRAMScopeRun.store;rewrite !rename_twice;reflexivity. Qed.
Lemma z_marks {A D0:Set} n(f:A->term label D0):sub_term f(rename zlib(@RadixRAMBuild.marks A n))=marks n.
Proof. unfold marks,RadixRAMBuild.marks;rewrite !rename_twice;induction n;cbn[I.marks rename sub_term map];now rewrite ?IHn. Qed.
Lemma site_list {A D0:Set} ps(f:A->term label D0):sub_term f(rename blib(@RadixRAMSourceBank.indices A ps))=indices ps.
Proof. unfold indices;induction ps as[|p ps IH];[reflexivity|cbn[RadixRAMSourceBank.indices rename sub_term map];now rewrite b_word,b_lift,IH]. Qed.
Lemma zeroed {A:Set} p(o:term label A):W.path pos table(equation(word p)(node(zlib(RadixRAMBuild.New RadixRAMBuild.Zero))[o]))(1+2*length p)(1+2*length p)
 (equation(node(zlib(RadixRAMBuild.New RadixRAMBuild.Zeroed))[word p;word(repeat false(length p))])o).
Proof. pose proof(@RadixRAMBuild.zeros unit p(var tt))as P0;pose proof(@W.transferred _ _ _ _ zlib(fun _:unit=>o)RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)build_rules _ _ _ _ P0)as G;
 cbn[RadixRAMBuild.zeroed graft place rename sub_graph sub_term map]in G;now rewrite !z_word in G. Qed.
Definition bank {A:Set} mode t(o:term label A):=graft zlib(fun _:unit=>node(New Open)[o])(@RadixRAMBuild.bank unit mode t(var tt)).
Definition completed {A:Set} mode t k n(o:term label A):=equation(node(zlib(RadixRAMBuild.New(RadixRAMBuild.Directory mode)))[store t;word k;marks n])(node(New Open)[o]).
Definition named {A:Set} mode raw count src ps env h db nr a(o:term label A):=ready mode(store raw)(word count)(store src)(indices ps)(store env)(word h)(store db)(marks nr)(word a)o.
Theorem attach {A:Set} w mode file rs raw extent nr(o:term label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->length extent=w->number extent=length rs->
 framed_region(map I.decoded rs)->placed(map I.decoded rs)0(library_node file)->Forall(RadixRAMSource.guarded(entries file))(RadixRAMScopeRun.file_facts(map I.decoded rs)0 file)->
 exists hd c src ps env h a n,length h=w/\number h=0/\length a<=w/\W.path pos table(completed mode raw extent nr o)n n(named mode raw c src ps env h hd nr a o)/\
 RadixRAMHeads.represents w rs 0 hd/\RadixRAMSourceBank.represents w(RadixRAMSourceBank.meaning(map I.decoded rs)(entries file))src/\length c=w/\number c=entries file/\
 Forall(fun k=>length k=w)ps/\map number ps=RadixRAMSourceBank.expected_sites(map I.decoded rs)file/\(forall k,length k=w->RadixRAMSourceBank.occupied k src<->In k ps)/\
 n<=(length rs+1)*(365*w+625).
Proof.
 intros M U Size W0 Count Frame X Guard;set(z:=repeat false(length extent));set(hk:=node(New(Heads mode))[word z;marks nr;o]).
 destruct(@RadixRAMHeads.heads unit w rs raw extent(var tt)M U W0 Count)as(hd&kind&a&i&Hop&Hd&Tag&Fab&Cost).
 pose proof(@W.transferred _ _ _ _ hlib(fun _:unit=>hk)RadixRAMHeads.pos pos RadixRAMHeads.table table(fun _=>eq_refl)head_rules _ _ _ _ Hop)as GH.
 cbn[RadixRAMHeads.run RadixRAMHeads.loop RadixRAMHeads.check RadixRAMHeads.built graft place rename sub_graph sub_term map]in GH;rewrite !h_word,!h_store in GH.
 set(sk:=node(New(Source mode))[store hd;marks nr;word a;o]).
 destruct(@RadixRAMPreparedFacts.guarded_directory unit w rs raw file z(var tt)M U Size ltac:(unfold z;now rewrite repeat_length) (RadixRAMBuild.initial_zero _) Frame X Guard)as(c&src&ps&env&h&j&Wh&Nh&Src&Wc&Num&Db&Keys&NumK&Domain&Scost).
 pose proof(@W.transferred _ _ _ _ blib(fun _:unit=>sk)RadixRAMSourceBank.pos pos RadixRAMSourceBank.table table(fun _=>eq_refl)bank_rules _ _ _ _ Src)as GS.
 cbn[RadixRAMSourceBank.start RadixRAMSourceBank.ready graft place rename sub_graph sub_term map]in GS;rewrite !b_word,!b_store,site_list in GS.
 exists hd,c,src,ps,env,h,a,(1+((1+2*length extent)+(1+(i+(1+(j+1))))));split;[exact Wh|split;[exact Nh|split;[exact Fab|]]];split.
 - eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply zeroed|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact GH|];eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact GS|apply W.one,W.firing;reflexivity].
 - split;[exact Hd|split;[exact Db|split;[exact Wc|split;[exact Num|split;[exact Keys|split;[exact NumK|split;[exact Domain|]]]]]]].
   pose proof(located_size _ _ _ X)as Lim;rewrite length_map in Lim;clear -Lim Cost Scost W0;nia. Qed.
Definition outcome {A:Set} w mode ws(o:term label A)g:=if S.accepted mode ws then exists file rs nr raw hd c src ps env h a,
 I.B.extracted mode(records(map number ws))(library_node file)nr/\map I.decoded rs=emit 0(library_node file)[]/\Forall(I.uniform w)rs/\RadixRAMBuild.registered w rs raw/\
 RadixRAMHeads.represents w rs 0 hd/\RadixRAMSourceBank.represents w(RadixRAMSourceBank.meaning(map I.decoded rs)(entries file))src/\length c=w/\number c=entries file/\
 Forall(fun k=>length k=w)ps/\map number ps=RadixRAMSourceBank.expected_sites(map I.decoded rs)file/\(forall k,length k=w->RadixRAMSourceBank.occupied k src<->In k ps)/\
 length h=w/\number h=0/\length a<=w/\g=named mode raw c src ps env h hd nr a o else g=equation(node(zlib(RadixRAMBuild.hd E))[])o.
Theorem connected_check_banks {A:Set} mode w ws t(o:term label A):let q:=length ws in let h:=Nat.log2_up q in
 q<2^w->Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path pos table(bank mode t o)d d g /\outcome w mode ws o g/\d<=1401*(q+1)*(w+1).
Proof.
 intros q h Q Width Reg Words;destruct(@RadixRAMBuild.connected_directory unit mode w ws t(var tt)Q Width Reg Words)as(g&d&Path&Data&Charge).
 pose proof(@W.transferred _ _ _ _ zlib(fun _:unit=>node(New Open)[o])RadixRAMBuild.pos pos RadixRAMBuild.table table(fun _=>eq_refl)build_rules _ _ _ _ Path)as G.
 fold(bank mode t o)in G;unfold RadixRAMBuild.outcome in Data;unfold outcome;destruct(S.accepted mode ws)eqn:Good.
 - destruct Data as(x&rs&nr&raw&extent&Ex&Eq0&U&M&W0&Sz&->).
   destruct(@RadixRAMPreparedFacts.extracted_file mode ws rs x nr Good Ex Eq0)as(file&->&X&Frame&Guard).
   assert(Bound:length rs<=q). { pose proof(f_equal (@length Framing.record)Eq0)as N;rewrite length_map,emitted_size in N;cbn[length]in N;pose proof(@I.count_rows mode _ _ nr Ex);pose proof(I.B.word_bound ws);unfold q;lia. }
   cbn[RadixRAMBuild.completed graft place rename sub_graph sub_term map]in G;rewrite z_store,z_word,z_marks in G.
   destruct(@attach A w mode file rs raw extent nr o M U ltac:(lia)W0 Sz Frame X Guard)as(hd&c&src&ps&env&d0&a&i&Wh&Nh&Fab&Attach&Hd&Src&Cw&Cv&K&KV&Dom&Ct).
   exists(named mode raw c src ps env d0 hd nr a o),(d+i);split;[eapply W.link;[exact G|exact Attach]|split].
   + exists file,rs,nr,raw,hd,c,src,ps,env,d0,a;split;[exact Ex|split;[exact Eq0|split;[exact U|split;[exact M|]]]];split;[exact Hd|split;[exact Src|split;[exact Cw|split;[exact Cv|split;[exact K|split;[exact KV|split;[exact Dom|split;[exact Wh|split;[exact Nh|split;[exact Fab|reflexivity]]]]]]]]]].
   + fold q in Charge;clear -Ct Bound Charge;nia.
 - subst g;cbn[graft place rename sub_graph sub_term map]in G;exists(equation(node(zlib(RadixRAMBuild.hd E))[])o),(d+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[reflexivity|fold q in Charge;nia]]. Qed.
Print Assumptions connected_check_banks.
Print Assumptions attach.
Print Assumptions signature.
Print Assumptions finite_signature.
