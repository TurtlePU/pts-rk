From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMAncestors RAMDeclarations
  Paths ClosedTarget CompactViews CompactMachine CompactScope CompactRecords ParallelJudgments RecordRequests RecordDecision FieldChecks FileDecision FileBindings FileClass TreeSpine TreeEncoding RAMCode RAMScope Projection
  PRAMPortData RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft RecordCodec NetWords NetBits NetAdd.
From PTSrk.ExplicitPTS.research Require RadixRAMRequests RadixRAMRequestRows RadixRAMObligationSites RadixRAMRankPlan RadixRAMSpine RadixRAMPrepared RadixRAMPreparedFacts RadixRAMSourceBank RadixRAMHeads RadixRAMBuild RadixRAMTrie RadixRAMEvents.
Import RadixRAMTrie RadixRAMTrie.I RadixRAMRequests RAMPortGraph ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition prep s:=RadixRAMRequests.Old(RadixRAMSpine.Old s).
Definition mark {A:Set} nr:=rename prep(@RadixRAMPrepared.marks A nr).
Definition ranks {A:Set} qs:=rename RadixRAMRequests.Old(@RadixRAMSpine.ids A qs).
Definition assets {A:Set} mode c src env h hd nr a:=if mode:bool then @node RadixRAMRequests.label A(RadixRAMRequests.New(RadixRAMRequests.Archive true))[c;src;env;hd;a]else node(RadixRAMRequests.New(RadixRAMRequests.Archive false))[c;src;env;h;hd;nr;a].
Definition output {A:Set} raw jobs data(o:term RadixRAMRequests.label A):=equation(node(RadixRAMRequests.New RadixRAMRequests.Collected)[raw;RadixRAMRequests.queue jobs(node(RadixRAMRequests.New RadixRAMRequests.Nil)[]);data])o.
Definition saved {A:Set} mode raw c src ps env h hd nr a(o:term RadixRAMRequests.label A):=equation(node(prep(RadixRAMPrepared.New(RadixRAMPrepared.Ready mode)))[raw;c;src;ps;env;h;hd;nr;a])(node(RadixRAMRequests.New RadixRAMRequests.Open)[o]).
Lemma prep_rules x y:RadixRAMRequests.table(prep x)(prep y)=option_map(place prep)(RadixRAMPrepared.table x y).
Proof. unfold prep;rewrite RadixRAMRequests.inherited,RadixRAMSpine.inherited;destruct(RadixRAMPrepared.table x y);[|reflexivity];cbn[option_map];now rewrite place_twice. Qed.
Lemma sp_word {A B:Set} k(f:A->term RadixRAMRequests.label B):sub_term f(rename RadixRAMRequests.Old(@RadixRAMSpine.word A k))=RadixRAMRequests.word k.
Proof. unfold RadixRAMRequests.word,RadixRAMSpine.word,RadixRAMBuild.word;induction k as[|a k IH];cbn[stream datum rename sub_term map];now rewrite ?IH. Qed.
Lemma sp_lift {A:Set} k:rename RadixRAMRequests.Old(@RadixRAMSpine.word A k)=RadixRAMRequests.word k. Proof. reflexivity. Qed.
Lemma pr_word {A B:Set} k(f:A->term RadixRAMRequests.label B):sub_term f(rename prep(@RadixRAMPrepared.word A k))=RadixRAMRequests.word k.
Proof. unfold RadixRAMRequests.word,RadixRAMSpine.word,RadixRAMPrepared.word,RadixRAMBuild.word;induction k as[|a k IH];cbn[stream datum rename sub_term map];now rewrite ?IH. Qed.
Lemma sp_store {A B:Set} t(f:A->term RadixRAMRequests.label B):sub_term f(rename RadixRAMRequests.Old(@RadixRAMSpine.store A t))=RadixRAMRequests.store t.
Proof. rewrite <-(@RadixRAMRequests.loc_store A B t f);unfold RadixRAMSpine.store;rewrite rename_twice;reflexivity. Qed.
Lemma pr_store {A B:Set} t(f:A->term RadixRAMRequests.label B):sub_term f(rename prep(@RadixRAMPrepared.store A t))=RadixRAMRequests.store t.
Proof. rewrite <-(@RadixRAMRequests.loc_store A B t f);unfold RadixRAMPrepared.store,RadixRAMBindings.store,RadixRAMLocal.store,RadixRAMChild.store,RadixRAMBuild.store;rewrite !rename_twice;reflexivity. Qed.
Lemma sp_marks {A B:Set} n(f:A->term RadixRAMRequests.label B):sub_term f(rename RadixRAMRequests.Old(@RadixRAMSpine.marks A n))=mark n.
Proof. unfold RadixRAMSpine.marks,mark,RadixRAMPrepared.marks,RadixRAMBuild.marks;rewrite !rename_twice;induction n;cbn[I.marks rename sub_term map];now rewrite ?IHn. Qed.
Lemma pr_marks {A B:Set} n(f:A->term RadixRAMRequests.label B):sub_term f(rename prep(@RadixRAMPrepared.marks A n))=mark n.
Proof. unfold mark,RadixRAMPrepared.marks,RadixRAMBuild.marks;rewrite !rename_twice;induction n;cbn[I.marks rename sub_term map];now rewrite ?IHn. Qed.
Lemma sp_ids {A B:Set} qs(f:A->term RadixRAMRequests.label B):sub_term f(rename RadixRAMRequests.Old(@RadixRAMSpine.ids A qs))=ranks qs.
Proof. unfold ranks;induction qs;[reflexivity|cbn[RadixRAMSpine.ids rename sub_term map];now rewrite sp_word,IHqs]. Qed.
Lemma pr_indices {A B:Set} qs(f:A->term RadixRAMRequests.label B):sub_term f(rename prep(@RadixRAMPrepared.indices A qs))=RadixRAMRequests.indices qs.
Proof. unfold RadixRAMPrepared.indices;rewrite rename_twice;induction qs;[reflexivity|cbn[RadixRAMSourceBank.indices rename sub_term map];rewrite RadixRAMRequests.site_cons;rewrite <-IHqs;f_equal;f_equal;apply RadixRAMRequests.bnd_word || (unfold RadixRAMSourceBank.word,RadixRAMSource.word,RadixRAMStatements.word,RadixRAMScopeRun.word,RadixRAMBindings.word,RadixRAMRequests.word,RadixRAMSpine.word,RadixRAMBuild.word,RadixRAMTrie.word;induction a;cbn[datum stream rename sub_term map];now rewrite ?IHa)]. Qed.
Lemma rank_cons {A:Set} k qs:@ranks A(k::qs)=node(RadixRAMRequests.Old(RadixRAMSpine.New RadixRAMSpine.Cons))[RadixRAMRequests.word k;ranks qs].
Proof. unfold ranks;cbn[RadixRAMSpine.ids rename map];reflexivity. Qed.
Lemma rank_queue {A:Set} qs raw sites acc(o:term RadixRAMRequests.label A):
 W.path RadixRAMRequests.pos RadixRAMRequests.table(equation(ranks qs)(node(RadixRAMRequests.New RadixRAMRequests.TreeRanks)[raw;sites;acc;o]))(S(length qs))(S(length qs))
 (RadixRAMRequests.walk raw sites(RadixRAMRequests.queue(map (@RadixRAMRequests.sort (list bool))(rev qs))acc)o).
Proof. revert acc;induction qs as[|k qs IH];intro acc;[apply W.one,W.firing;reflexivity|].
 cbn[length rev];rewrite map_app;cbn[map];rewrite RadixRAMRequests.append_queue,rank_cons;eapply W.step with(v:=1);[apply W.firing;reflexivity|apply IH]. Qed.
Definition domain_keys w xs f ps:=Forall(fun k=>length k=w)ps/\map number ps=RadixRAMSourceBank.expected_sites xs f.
Lemma read_keys w rs f ps:placed(map I.decoded rs)0(library_node f)->domain_keys w(map I.decoded rs)f ps->
 Forall(fun k=>length k=w/\number k<length rs)ps.
Proof. intros X[W Em];pose proof(@RadixRAMObligationSites.expected_bounds _ f X)as Range;rewrite <-Em,Forall_map,Forall_forall in Range;rewrite Forall_forall in W|-*;intros k K;split;[auto|specialize(Range k K);now rewrite length_map in Range]. Qed.
Lemma count_sites t:length(RadixRAMRankPlan.sites t)=RadixRAMEvents.size_ t.
Proof. induction t;cbn[RadixRAMRankPlan.sites RadixRAMEvents.size_];rewrite ?length_app,?length_app,?IHt,?IHt1,?IHt2;cbn[length];lia. Qed.
Lemma key_count w rs f ps:placed(map I.decoded rs)0(library_node f)->domain_keys w(map I.decoded rs)f ps->length ps<=length rs.
Proof. intros X[W Em];pose proof(f_equal (@length nat)Em)as Sz;rewrite length_map,RadixRAMObligationSites.positions,length_rev,count_sites in Sz;pose proof(RadixRAMEvents.file_count(map I.decoded rs)f 0);pose proof(located_size _ _ _ X)as N;rewrite length_map in N;lia. Qed.
Theorem compact {A:Set} w rs raw f ps c src env h hd marker a(o:term RadixRAMRequests.label A):RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->
 placed(map I.decoded rs)0(library_node f)->domain_keys w(map I.decoded rs)f ps->
 exists jobs n,W.path RadixRAMRequests.pos RadixRAMRequests.table(saved false(RadixRAMRequests.store raw)c src(RadixRAMRequests.indices ps)env h hd marker a o)n n(output(RadixRAMRequests.store raw)jobs(assets false c src env h hd marker a)o)/\
 (forall D,map(fun j=>RadixRAMRequests.interpret(map I.decoded rs)D(RadixRAMRequests.map_job number j))jobs=flat_map(at_node(map I.decoded rs)D)(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan(map I.decoded rs)0 f)))/\
 Forall(RadixRAMRequests.valid_job w)jobs/\n<=(length rs+1)*(316*w+545).
Proof. intros M U Size X Keys;set(z:=assets false c src env h hd marker a);destruct(@RadixRAMRequests.all_sites A w rs raw ps M U Size(@read_keys w rs f ps X Keys)(node(RadixRAMRequests.New RadixRAMRequests.Nil)[])(node(RadixRAMRequests.New RadixRAMRequests.Return)[z;o]))as(jobs&i&Go&Law&Widths&Cost).
 exists jobs,(1+(i+1));split;[eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact Go|apply W.one,W.firing;reflexivity]|split;[intro D;rewrite Law,(proj2 Keys),RadixRAMObligationSites.positions,rev_involutive;reflexivity|split;[exact Widths|pose proof(@key_count w rs f ps X Keys);nia]]]. Qed.
Lemma root_first xs ds e t:exists tail,RadixRAMSourceBank.expected_sites xs(next_entry empty_lib(TreeSpine.nest ds e)t)=0::tail.
Proof. rewrite RadixRAMObligationSites.positions;set(ps:=RadixRAMRankPlan.sites(RadixRAMEvents.code_plan xs(child xs 0 1)(TreeSpine.nest ds e))).
 change(rev(RadixRAMRankPlan.sites(RadixRAMEvents.file_plan xs 0(next_entry empty_lib(TreeSpine.nest ds e)t))))with(rev(([child xs 0 0]++ps)++[0]));rewrite rev_app_distr;cbn[rev List.app];eauto. Qed.
Lemma nest_count ds e:length ds<=nodes(proof_node(TreeSpine.nest ds e)).
Proof. induction ds;cbn[TreeSpine.nest length proof_node nodes];lia. Qed.
Lemma domain_length xs n:forall p,length(RadixRAMSpine.domains xs p n)=n. Proof. induction n;intro p;cbn[RadixRAMSpine.domains length];now rewrite ?IHn. Qed.
Definition test_job xs D a(j:RadixRAMRequests.job(list bool)):=RecordDecision.test xs D a(read_rank xs D a)(RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j)).
Lemma forallb_map {A B:Type}(f:B->bool)(g:A->B)xs:forallb f(map g xs)=forallb(fun x=>f(g x))xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma tested_rows xs D a js ps:map(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j))js=flat_map(at_node xs D)ps->
 forallb(test_job xs D a)js=RadixRAMObligationSites.all_bits xs D a ps.
Proof. intro Eq0;unfold test_job;rewrite <-(forallb_map (RecordDecision.test xs D a(read_rank xs D a))(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j))js),Eq0;clear Eq0;unfold RadixRAMObligationSites.all_bits;induction ps;[reflexivity|cbn[flat_map forallb];rewrite forallb_app,IHps;reflexivity]. Qed.
Lemma tested_ranks xs D a ks:forallb(test_job xs D a)(map (@RadixRAMRequests.sort (list bool))ks)=forallb(fun p=>TreeSpine.own xs D a(sort_test p))(map number ks).
Proof. rewrite !forallb_map;reflexivity. Qed.
Definition plug {A:Set}(xs:list(term RadixRAMRequests.label A))(i:nat):=nth i xs(node(RadixRAMRequests.New RadixRAMRequests.Nil)[]).
Definition tree_rows xs D n f:=flat_map(at_node xs D)(rev(tl(RadixRAMSourceBank.expected_sites xs f)))++
 map sort_test(RadixRAMSpine.domains xs(child xs 0 1)n)++[type_test(TreeSpine.position xs(child xs 0 1)n)inline_field(single(RecordRequests.raw_at(child xs 0 2)))].
Theorem tree {A:Set} w rs raw ds e t ps z c src env hd a(o:term RadixRAMRequests.label A):let xs:=map I.decoded rs in let f:=next_entry empty_lib(TreeSpine.nest ds e)t in
 RadixRAMBuild.registered w rs raw->Forall(I.uniform w)rs->length rs<2^w->placed xs 0(library_node f)->domain_keys w xs f ps->length z=w->number z=0->
 exists jobs n,W.path RadixRAMRequests.pos RadixRAMRequests.table(saved true(RadixRAMRequests.store raw)c src(RadixRAMRequests.indices ps)env(RadixRAMRequests.word z)hd(mark(length ds))a o)n n(output(RadixRAMRequests.store raw)jobs(assets true c src env(RadixRAMRequests.word z)hd(mark(length ds))a)o)/\
 (forall D arrays,forallb(test_job xs D arrays)jobs=TreeSpine.physical xs D arrays(child xs 0 1)(length ds)(child xs 0 2))/\
 (forall D,map(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j))jobs=tree_rows xs D(length ds)f)/\ Forall(RadixRAMRequests.valid_job w)jobs/\n<=(length rs+2)*(405*w+710).
Proof.
 intros xs f M U Size X Keys Wz Z;pose proof(@read_keys w rs f ps X Keys)as Range;destruct Keys as[Ws Domain];pose proof(@root_first xs ds e t)as[tail Eq0].
 fold f in Eq0;destruct ps as[|first ps];[rewrite Eq0 in Domain;discriminate|];assert(Tail:map number ps=tl(RadixRAMSourceBank.expected_sites xs f))by(rewrite <-Domain;reflexivity).
 pose proof(Forall_inv Range)as[Wfirst _];pose proof(Forall_inv_tail Range)as Ktail.
 set(bundle:=assets true c src env(RadixRAMRequests.word z)hd(mark(length ds))a);set(ret:=node(RadixRAMRequests.New RadixRAMRequests.Return)[bundle;o]).
 set(socket:=plug[c;src;RadixRAMRequests.indices(first::ps);env;hd;a;node(RadixRAMRequests.New RadixRAMRequests.FromTree)[o]]).
 destruct(@RadixRAMSpine.tree_tasks nat w rs raw ds e t z(var 0)(var 1)(var 2)(var 3)(var 4)(var 5)(var 6)M U Size Wz Z X)as(last&target&ranks0&i&Go&Wl&Nl&Wt&Nt&Wr&Nr&Cost).
 pose proof(@W.transferred _ _ _ _ RadixRAMRequests.Old socket RadixRAMSpine.pos RadixRAMRequests.pos RadixRAMSpine.table RadixRAMRequests.table(fun _=>eq_refl)RadixRAMRequests.inherited _ _ _ _ Go)as G.
 cbn[RadixRAMSpine.enter RadixRAMSpine.output RadixRAMSpine.pack graft place rename sub_graph sub_term map]in G;rewrite !sp_store,!sp_word,sp_marks,sp_ids in G.
 cbn[socket plug nth]in G;set(extra:=@RadixRAMRequests.queue A [RadixRAMRequests.inline last target](node(RadixRAMRequests.New RadixRAMRequests.Nil)[]));set(dom:=map (@RadixRAMRequests.sort (list bool))ranks0).
 pose proof(@rank_queue A(rev ranks0)(RadixRAMRequests.store raw)(RadixRAMRequests.indices ps)extra ret)as Ranks;rewrite rev_involutive,length_rev in Ranks;fold dom in Ranks.
 destruct(@RadixRAMRequests.all_sites A w rs raw ps M U Size Ktail (RadixRAMRequests.queue dom extra)ret)as(rowjobs&j&Rows&RowLaw&Valid&Cj).
 exists(rowjobs++dom++[RadixRAMRequests.inline last target]),(1+(i+(1+(1+(1+((2+length first)+(S(length ranks0)+(j+1))))))));split.
 - unfold output;rewrite !RadixRAMRequests.append_queue;fold extra;fold dom.
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[exact G|].
   eapply W.link;[apply W.one,W.firing;reflexivity|];eapply W.link;[apply W.one,W.firing;reflexivity|];rewrite RadixRAMRequests.site_cons.
   set(z0:=(@ranks A(rev ranks0),node(RadixRAMRequests.New RadixRAMRequests.TreeRanks)[RadixRAMRequests.store raw;RadixRAMRequests.indices ps;extra;ret])).
   eapply W.link with(h:=RadixRAMRequests.act(RadixRAMRequests.discard(RadixRAMRequests.word first)z0));[apply W.one,W.firing;reflexivity|];eapply W.link;[exact(@RadixRAMRequests.dispose A first z0)|];eapply W.link;[exact Ranks|];eapply W.link;[exact Rows|apply W.one,W.firing;reflexivity].
 - split.
   + intros D arrays;rewrite !forallb_app;unfold dom;rewrite tested_ranks,Nr,RadixRAMSpine.domains_correct;rewrite(@tested_rows xs D arrays rowjobs _ (RowLaw D)),Tail.
     unfold f;fold xs;rewrite (@RadixRAMObligationSites.scratch_tail xs D arrays(child xs 0 1)ds e t X eq_refl);cbn[forallb];unfold test_job;cbn[RadixRAMRequests.map_job RadixRAMRequests.interpret];rewrite Nl,Nt,andb_true_r;unfold TreeSpine.physical,TreeSpine.result_bit,TreeSpine.own;now rewrite andb_assoc.
   + split.
     { intro D;unfold tree_rows;fold xs in Nr,Nl,Nt;rewrite !map_app,RowLaw,Tail;unfold dom;rewrite !map_map;cbn[map RadixRAMRequests.map_job RadixRAMRequests.interpret];rewrite Nl,Nt;f_equal;f_equal;rewrite <-Nr,map_map;reflexivity. }
     split.
     * rewrite !Forall_app;split;[exact Valid|split].
       -- unfold dom;rewrite Forall_map,Forall_forall;intros k K;change(Forall(RadixRAMRequestRows.sized w)[k]);constructor;[|constructor].
          assert(Wk:length k=w)by(exact(proj1(Forall_forall _ _)Wr k K));unfold RadixRAMRequestRows.sized;rewrite Wk;split;auto.

       -- unfold RadixRAMRequests.valid_job;cbn[RadixRAMRequests.fields_of];repeat constructor;try lia.
     * assert(Le:length ds<=length rs)by(pose proof(nest_count ds e);pose proof(located_size _ _ _ X)as N;unfold xs,f in N;rewrite length_map in N;cbn[library_node nodes]in N;lia).
       assert(Sz:length ps<=length rs)by(pose proof(@key_count w rs f(first::ps)X(conj Ws Domain))as B;cbn[length]in B;lia).
       assert(K:length ranks0=length ds)by(pose proof(f_equal (@length nat)Nr)as R;now rewrite length_map,domain_length in R).
       clear -Cost Cj Wfirst K Le Sz;nia. Qed.
Lemma code_layout xs c:forall d p,proof_node c=proof_node d->RadixRAMEvents.code_plan xs p c=RadixRAMEvents.code_plan xs p d.
Proof. induction c;destruct d;intros p E0;try destruct name;try destruct name0;cbn[proof_node]in E0;try discriminate;cbn[RadixRAMEvents.code_plan];try solve[f_equal;f_equal;exact E0|reflexivity].
 all:f_equal;first[apply IHc1;congruence|apply IHc2;congruence|apply IHc;congruence|f_equal;exact E0]. Qed.
Lemma file_layout xs f:forall g p,library_node f=library_node g->RadixRAMEvents.file_plan xs p f=RadixRAMEvents.file_plan xs p g.
Proof. induction f;destruct g;intros p E0;cbn[library_node]in E0;try discriminate;cbn[RadixRAMEvents.file_plan];try reflexivity.
 f_equal;first[apply IHf;congruence|apply code_layout;congruence|f_equal;exact E0]. Qed.
Lemma entry_count f:forall g,library_node f=library_node g->entries f=entries g.
Proof. induction f;destruct g;cbn[library_node entries];intros Eq0;try discriminate;try reflexivity;injection Eq0 as E0;f_equal;auto. Qed.
Definition input {A:Set} mode bank(o:term RadixRAMRequests.label A):=graft prep(fun _:unit=>node(RadixRAMRequests.New RadixRAMRequests.Open)[o])(@RadixRAMPrepared.bank unit mode bank(var tt)).
Definition rejecting {A:Set}(o:term RadixRAMRequests.label A):=equation(node(prep(RadixRAMPrepared.zlib(RadixRAMBuild.hd NetWords.E)))[])o.
Definition tree_answer {A:Set} w ws(o:term RadixRAMRequests.label A) g:=if S.accepted true ws then exists cl rs raw hd c src env h a jobs ps,
 let xs:=map I.decoded rs in let f:=RadixRAMPreparedFacts.generated_file cl in let n:=length(TreeEncoding.forward(RAMCode.declarations(local_claim cl))) in
 RAMScope.decode(records(map number ws))=Some cl/\xs=emit 0(library_node f)[]/\Forall(I.uniform w)rs/\RadixRAMBuild.registered w rs raw/\
 RadixRAMHeads.represents w rs 0 hd/\RadixRAMSourceBank.represents w(RadixRAMSourceBank.meaning xs(entries f))src/\length c=w/\number c=entries f/\
 length h=w/\number h=0/\length a<=w/\domain_keys w xs f ps/\(forall k,length k=w->RadixRAMSourceBank.occupied k src<->In k ps)/\length rs<=length ws/\Forall(RadixRAMRequests.valid_job w)jobs/\
 (forall D arr,forallb(test_job xs D arr)jobs=TreeSpine.physical xs D arr(child xs 0 1)n(child xs 0 2))/\(forall D,map(fun j=>RadixRAMRequests.interpret xs D(RadixRAMRequests.map_job number j))jobs=tree_rows xs D n f)/\
 g=output(RadixRAMRequests.store raw)jobs(assets true(RadixRAMRequests.word c)(RadixRAMRequests.store src)(RadixRAMRequests.store env)(RadixRAMRequests.word h)(RadixRAMRequests.store hd)(mark n)(RadixRAMRequests.word a))o
 else g=rejecting o.
Theorem tree_bank {A:Set} w ws t(o:term RadixRAMRequests.label A):let q:=length ws in let h:=Nat.log2_up q in q<2^w->Forall(fun x:list bool=>length x=w)ws->
 regular h t->NetWords.words t=map stream ws++repeat Blank(2^h-q)->
 exists g d,W.path RadixRAMRequests.pos RadixRAMRequests.table(input true t o)d d g /\tree_answer w ws o g/\d<=2825*(q+1)*(w+1).
Proof.
 intros q h Q Width Reg Words;destruct(@RadixRAMPrepared.connected_check_banks unit true w ws t(var tt)Q Width Reg Words)as(g&d&Path&Data&Charge).
 pose proof(@W.transferred _ _ _ _ prep(fun _:unit=>node(RadixRAMRequests.New RadixRAMRequests.Open)[o])RadixRAMPrepared.pos RadixRAMRequests.pos RadixRAMPrepared.table RadixRAMRequests.table(fun _=>eq_refl)prep_rules _ _ _ _ Path)as G.
 fold(input true t o)in G;unfold RadixRAMPrepared.outcome in Data;unfold tree_answer;destruct(S.accepted true ws)eqn:Good.
 - destruct Data as(f&rs&nr&raw&hd&c&src&ps&env&z&a&Ex&Em&U&M&Hd&Src&Cw&Cv&K&KV&Dom&Zw&Zn&Wa&->).
   assert(Bound:length rs<=q). { pose proof(f_equal (@length Framing.record)Em)as N;rewrite length_map,emitted_size in N;cbn[length]in N;pose proof(@I.count_rows true _ _ nr Ex);pose proof(I.B.word_bound ws);unfold q;lia. }
   destruct Ex as[cl[Decode[Layout Marker]]];set(file:=RadixRAMPreparedFacts.generated_file cl);change(library_node f=library_node file)in Layout.
   pose proof(@file_layout(map I.decoded rs)f file 0 Layout)as Same;pose proof(@entry_count f file Layout)as Count;rewrite Count in Cv,Src;rewrite !RadixRAMObligationSites.positions,Same in KV;rewrite <-RadixRAMObligationSites.positions in KV;rewrite Layout in Em.
   destruct cl as[g C e target];set(ds:=TreeEncoding.forward(local_decls C));set(code:=local_code e);assert(Mk:nr=length ds)by exact Marker;subst nr.
   assert(X:placed(map I.decoded rs)0(library_node file))by(rewrite Em;now exists []).
   destruct(@tree A w rs raw ds code (Projection.prefix_tree target) ps z (RadixRAMRequests.word c)(RadixRAMRequests.store src)(RadixRAMRequests.store env)(RadixRAMRequests.store hd)(RadixRAMRequests.word a)o M U ltac:(lia)X(conj K KV)Zw Zn)as(jobs&i&Tree&Law&Rows0&Safe&Cost).
   cbn[RadixRAMPrepared.named RadixRAMPrepared.ready graft place rename sub_graph sub_term map]in G;rewrite !pr_store,!pr_word,pr_marks,pr_indices in G.
   exists(output(RadixRAMRequests.store raw)jobs(assets true(RadixRAMRequests.word c)(RadixRAMRequests.store src)(RadixRAMRequests.store env)(RadixRAMRequests.word z)(RadixRAMRequests.store hd)(mark(length ds))(RadixRAMRequests.word a))o),(d+i);split;[eapply W.link;[exact G|exact Tree]|split].
   + exists(RAMScope.sequent C e target),rs,raw,hd,c,src,env,z,a,jobs,ps;split;[exact Decode|split;[exact Em|split;[exact U|split;[exact M|split;[exact Hd|split;[exact Src|]]]]]].
     split;[exact Cw|split;[exact Cv|split;[exact Zw|split;[exact Zn|split;[exact Wa|split;[exact(conj K KV)|split;[exact Dom|split;[exact Bound|split;[exact Safe|split;[exact Law|split;[exact Rows0|reflexivity]]]]]]]]]]].
   + fold q in Charge;clear -Charge Cost Bound;nia.
 - subst g;cbn[graft place rename sub_graph sub_term map]in G;exists(rejecting o),(d+1);split;[eapply W.link;[exact G|apply W.one,W.firing;reflexivity]|split;[reflexivity|fold q in Charge;nia]]. Qed.
Print Assumptions tree_bank.
Print Assumptions tree.
Print Assumptions compact.
