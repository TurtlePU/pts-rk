From PTSrk.ExplicitPTS.research Require RadixScatterNextParallel.
From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool Lia.
From PTSrk.ExplicitPTS Require Import NetVector RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortInjection.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
 RadixSortedRead RadixLookup RadixConnectedLookup RadixScatter RadixScatterPair RadixReplyTraversal RadixOpenPorts
 RadixReplyMachine RadixReplyPorts RadixReplyCollect RadixReplyController RadixReplyValues RadixReplyRows RadixGatherPorts RadixGatherPairPorts.
From PTSrk.ExplicitPTS.research Require RadixScatterPairPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Context {S:Set}(i:RadixReplyPorts.symbol->S)(pos:S->bool)(rules:S->S->option(graph@{Set Set Set Set} S nat)).
Hypotheses (polar:forall s,pos(i s)=RadixReplyPorts.positive s)
 (table_in:forall p n,rules(i p)(i n)=option_map(place i)(RadixReplyPorts.table p n)).
Definition sort s:=i(Sort s).
Definition cmd c:=i(Cmd c).
Definition pair c:=i(Pair c).
Definition obj {A:Set} x:term S A:=material(RadixOpenPorts.lit i x).
Lemma obj_eq {A:Set} x:@obj A x=rename i(material x). Proof. symmetry;apply lit_term. Qed.
Lemma sort_twice {A:Set} (x:term RadixPorts.symbol A):rename i(rename Sort x)=rename sort x.
Proof. revert x;fix IH 1;intros [j|s ws];[reflexivity|]. cbn [rename];rewrite map_map;f_equal;induction ws;cbn [map];[reflexivity|f_equal;auto]. Qed.
Lemma sort_graph {A:Set}(g:graph RadixPorts.symbol A):place i(place Sort g)=place sort g.
Proof. induction g;cbn [place];rewrite ?sort_twice,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma sort_polar s:pos(sort s)=RadixPorts.positive s. Proof. apply polar. Qed.
Lemma sort_table a b:rules(sort a)(sort b)=option_map(place sort)(RadixPorts.table a b).
Proof. unfold sort;rewrite table_in,rules_sort;destruct(RadixPorts.table a b);[cbn;rewrite sort_graph|];reflexivity. Qed.

Definition job {A:Set} q(x:term S A):=equation(obj(RadixReplyPorts.target q))
 (agent(RadixOpenPorts.form i(RadixReplyPorts.op q))[x]).
Definition done_ {A:Set} v(x:term S A):=equation(obj(RadixReplyPorts.response v))x.
Lemma visit_path {A:Set} q d w v (x:term S A):finishes run join (Job q)d w v ->
 RadixScatterNextParallel.trail pos rules (job q x)d w(done_ v x).
Proof. intro F;exact(@protected_run _ _ i positive pos table rules polar table_in
 _ _ _ RadixReplyPorts.target RadixReplyPorts.op RadixReplyPorts.response RadixReplyPorts.first RadixReplyPorts.second
 run join (@RadixReplyPorts.entered) ltac:(intros ? [] [s t];reflexivity) ltac:(intros ? [] [s t] [u r];reflexivity)
 A _ _ _ _ x F). Qed.
Definition cleanjob {A:Set} q(x:term S A):=equation(obj(RadixReplyCollect.focus q))
 (agent(RadixOpenPorts.form i(RadixReplyCollect.handler q))[x]).
Definition cleaned {A:Set} v(x:term S A):=equation(obj(RadixReplyCollect.reply_lit v))x.
Lemma clean_path {A:Set} q d w v (x:term S A):finishes act merge (Job q)d w v ->
 RadixScatterNextParallel.trail pos rules (cleanjob q x)d w(cleaned v x).
Proof. intro F;exact(@protected_run _ _ i positive pos table rules polar table_in
 _ _ _ RadixReplyCollect.focus RadixReplyCollect.handler RadixReplyCollect.reply_lit RadixReplyCollect.first RadixReplyCollect.second
 act merge (@RadixReplyCollect.entered) ltac:(intros ? [] [s|];reflexivity) ltac:(intros ? [] [s|] [t|];reflexivity)
 A _ _ _ _ x F). Qed.
Definition computing {A:Set} ps t(o:term S A):=equation(obj(commands ps))(node(cmd Loop)[obj(RadixReplyPorts.bank t);o]).
Local Ltac fire := apply RadixScatterNextParallel.firing;unfold computing,job,done_ in * |-;cbn [computing commands done_ job cleanjob cleaned cmd sort obj RadixOpenPorts.lit RadixOpenPorts.form
 RadixReplyPorts.target RadixReplyPorts.op RadixReplyPorts.response RadixReplyCollect.focus RadixReplyCollect.handler RadixReplyCollect.reply_lit
 RadixReplyTraversal.agent RadixReplyTraversal.kind RadixReplyTraversal.stored material encounter map fst snd List.app];
 unfold cmd,sort;rewrite ?polar,?table_in;cbn [RadixReplyPorts.positive RadixReplyPorts.table option_map];
 rewrite ?table_in;reflexivity.

Lemma one_field {A:Set} p ps t(o:term S A):exists d w,
 RadixScatterNextParallel.trail pos rules (computing(p::ps)t o) d w (computing ps(sweep p t)o) /\ d<=6*high t+7 /\ w<=10*count t.
Proof.
 destruct (visit_exec t (Up p)) as [d [v [Go [D V]]]].
 set (a:=visit(Up p)t). destruct (visit_exec (snd a) (Down p None))as [e [u [Finish [E U]]]].
 exists(1+(d+(1+(e+(1+0))))),(1+(v+(1+(u+(1+0)))));split.
 - eapply RadixScatterNextParallel.step_closed with(h:=job (RadixReplyMachine.Walk (Up p)t)(node(cmd(NextDown p))[obj(commands ps);o]));[fire|].
   eapply RadixScatterNextParallel.append;[exact (visit_path (node(cmd(NextDown p))[obj(commands ps);o]) Go)|].
   eapply RadixScatterNextParallel.step_closed with(h:=job (RadixReplyMachine.Walk (Down p None)(snd a))(node(cmd Next)[obj(commands ps);o]));[fire|].
   eapply RadixScatterNextParallel.append;[exact (visit_path (node(cmd Next)[obj(commands ps);o]) Finish)|].
   eapply RadixScatterNextParallel.step_closed with(h:=computing ps(sweep p t)o);[fire|constructor].
 - destruct (visit_shape t (Up p)) as [H C];fold a in H,C;rewrite H in E;rewrite C in U;lia.
Qed.
Lemma many {A:Set} ps t (o:term S A) : exists d w,
 RadixScatterNextParallel.trail pos rules (computing ps t o) d w (computing [] (final ps t) o) /\
 d<=length ps*(6*high t+7) /\ w<=length ps*(10*count t).
Proof.
 revert t;induction ps as [|p ps IH];intro t;[exists 0,0;split;[constructor|cbn;lia]|].
 destruct (one_field p ps t o) as [d [w [X [D W]]]],(IH(sweep p t))as [e [v [Y [E V]]]].
 exists(d+e),(w+v);split;[apply RadixScatterNextParallel.append with(h:=computing ps(sweep p t)o);assumption|].
 destruct(sweep_shape p t) as [H C];rewrite H in E;rewrite C in V;cbn [length Nat.mul];lia.
Qed.


Definition destination {A:Set} h(o:term S A):=node(cmd ToSort)[rename sort(RadixPorts.counter h);o].
Definition proceed {A:Set} ps h(o:term S A):=node(cmd Open)[node(cmd Next)[obj(commands ps);destination h o]].
Definition begin {A:Set} ps t h(o:term S A):=equation(obj(rawtree t))(proceed ps h o).
Theorem controller {A:Set} ps t h limit (o:term S A):
 let u:=final ps (initial t) in Forall (spent limit)(items u) ->
 exists d w, RadixScatterNextParallel.trail pos rules (begin ps t h o)d w (scatter_start sort h(collect u)o) /\
 d<=6*height t+limit+9+length ps*(6*height t+7) /\
 w<=leaves t*(limit+12)+length ps*(10*leaves t)+3.
Proof.
 intros u Sp. destruct (load_exec t) as [d [w [Load [D W]]]].
 destruct(many ps (initial t)(destination h o)) as [e [v [Run [E V]]]].
 destruct(collect_exec u Sp) as [dc [wc [Clean [Dc Wc]]]].
 exists(d+(1+(e+(1+(dc+(1+0)))))),(w+(1+(v+(1+(wc+(1+0))))));split.
 - eapply RadixScatterNextParallel.append;[exact (visit_path (node(cmd Next)[obj(commands ps);destination h o]) Load)|].
   eapply RadixScatterNextParallel.step_closed with(h:=computing ps(initial t)(destination h o));[fire|].
   eapply RadixScatterNextParallel.append;[exact Run|].
   eapply RadixScatterNextParallel.step_closed with(h:=cleanjob(RadixReplyCollect.Start u)(destination h o));[fire|].
   eapply RadixScatterNextParallel.append;[exact (clean_path (destination h o) Clean)|].
   eapply RadixScatterNextParallel.step_closed with(h:=scatter_start sort h(collect u)o);[|constructor].
   destruct(collect u)as [z|];unfold cleaned,destination,scatter_start.
   + apply RadixScatterNextParallel.firing. change (encounter pos rules (node(i(Cmd(Collected true)))[obj(output_tree z)])
       (node(i(Cmd ToSort))[rename sort(RadixPorts.counter h);o])=Some(equation(rename sort(RadixPorts.counter h))
       (node(sort RadixPorts.Iterate)[rename sort(RadixPorts.tree z);o]))).
     cbn [encounter];rewrite !polar,table_in;cbn [positive table option_map];
     rewrite obj_eq,tree_sort,sort_twice;reflexivity.
   + apply RadixScatterNextParallel.firing. change (encounter pos rules (node(i(Cmd(Collected false)))[])
       (node(i(Cmd ToSort))[rename sort(RadixPorts.counter h);o])=Some(equation(rename sort(RadixPorts.counter h))
       (node(sort RadixPorts.Iterate)[node(sort RadixPorts.EmptyTree)[];o]))).
     cbn [encounter];rewrite !polar,table_in;reflexivity.
 - destruct(initial_shape t) as [H C],(final_shape ps(initial t)) as [H' C'];fold u in H',C'.
   rewrite H',H in Dc;rewrite C',C in Wc;rewrite H in E;rewrite C in V;split;[lia|nia].
Qed.
Definition start {A:Set} aw cw vw h cmp home val t(o:term S A):graph@{Set Set Set Set} S A:=
 scatter_start sort (Datatypes.S aw)(input aw cmp home val t)(proceed (phases cw vw)h o).
Lemma first_sort {A:Set} aw cw vw h cmp home val t (o:term S A):
 let kw:=Datatypes.S aw in let K:=leaves t in let G:=height t+kw in
 exists rt d w,
   RadixScatterNextParallel.trail pos rules (start aw cw vw h cmp home val t o) d w (begin (phases cw vw) rt h o) /\
   seq_of rt=map (encoded cmp home val)(sorted aw(seq_of t)) /\
   leaves rt=K /\ height rt<=G /\ d<=1+kw*(3*G+4) /\ w<=1+kw*(5*K+3).
Proof.
 intros kw K G. set (o':=proceed (phases cw vw) h o).
 destruct (@guarded_scatter _ sort pos rules sort_polar sort_table A kw(input aw cmp home val t)o') as [d [w [Run [D W]]]].
 pose proof (iter_shape kw(input aw cmp home val t)) as [L H].
 pose proof (private_sort_contents kw(input aw cmp home val t)) as Result.
 fold (RadixScatter.returned kw(input aw cmp home val t)) in L,H,Result.
 assert (Skips:forall x,skipn kw(RadixLookup.key aw x)=[]).
 { intro x;apply skipn_all2;unfold RadixLookup.key,kw;rewrite length_firstn;lia. }
 change (opt_contents(input aw cmp home val t)) with (seq_of(rmap (private aw cmp home val) t)) in Result.
 rewrite mapped_contents,(@sort_commutes _ _ (private aw cmp home val) (RadixLookup.key aw) fst _ kw ltac:(intro;reflexivity)), map_map in Result.
 assert (C:opt_contents(RadixScatter.returned kw(input aw cmp home val t))=map (fun x=>(@nil bool,RadixSortedRead.emit(encoded cmp home val x)))(sorted aw (seq_of t))).
 { rewrite Result;apply map_ext;intro x;unfold private,moving;cbn [fst snd];rewrite Skips;reflexivity. }
 clear Result. destruct (mapped_shape (private aw cmp home val) t) as [Cnt Hei].
 change (opt_leaves(input aw cmp home val t)) with (leaves(rmap (private aw cmp home val) t)) in L,W.
 change (opt_height(input aw cmp home val t)) with (height(rmap (private aw cmp home val) t)) in H,D.
 rewrite Cnt in L,W;rewrite Hei in H,D.
 destruct(RadixScatter.returned kw(input aw cmp home val t)) as [out|] eqn:Output;[|cbn in L;pose proof(positive_leaves t);lia].
 cbn [opt_contents] in C.
 assert (Good:Forall clean(seq_of out)).
 { rewrite C,Forall_map;apply Forall_forall;intros x _;split;[reflexivity|];cbn [snd];rewrite decode_emit;reflexivity. }
 exists(decoded_tree out),d,w;split.
 - unfold start;fold kw o'. unfold begin;fold o'.
   unfold scatter_end in Run;change (RadixPorts.bucket(Some out)) with (@RadixPorts.tree A out) in Run.
   pose proof (f_equal (@rename _ _ i A) (@decoded_ports A out Good)) as Shape. rewrite sort_twice in Shape. rewrite <-obj_eq in Shape. rewrite Shape in Run;exact Run.
 - destruct(decoded_shape out) as [Lc Hc]. cbn [opt_height opt_leaves] in H,L.
   split.
   + etransitivity;[apply decoded_contents|]. etransitivity;[apply f_equal;exact C|].
     rewrite map_map;apply map_ext;intro x;apply decode_emit.
   + split;[etransitivity;[exact Lc|exact L]|]. split;[eapply Nat.le_trans;[apply Nat.eq_le_incl;exact Hc|exact H]|]. split;[exact D|exact(proj2 W)].
Qed.



Local Abbreviation Psort:=RadixScatterPairPorts.Sort.
Local Abbreviation Pcmd:=RadixScatterPairPorts.Cmd.
Local Abbreviation dir:=RadixScatterPairPorts.directory.
Local Abbreviation pdraw:=RadixScatterPairPorts.drawing.
Local Abbreviation ptab:=RadixScatterPairPorts.table.
Local Abbreviation ppos:=RadixScatterPairPorts.positive.
Local Abbreviation pval:=RadixScatterPairPorts.values.
Local Abbreviation pout:=RadixScatterPairPorts.output.
Local Abbreviation sites:=RadixScatterPairPorts.sites.
Local Abbreviation layout:=RadixScatterPairPorts.layout.
Local Abbreviation assemble:=RadixScatterPairPorts.assemble.
Local Abbreviation indexed:=RadixScatterPairPorts.indexed.
Local Abbreviation rec:=RadixScatterPairPorts.record.
Local Abbreviation pair_data:=RadixScatterPairPorts.pair_data.


Definition into_pair s:=i(pair_symbol s).
Lemma pair_polar s:pos(into_pair s)=ppos s.
Proof. unfold into_pair;rewrite polar;apply RadixGatherPairPorts.pair_polar. Qed.
Lemma pair_twice {A:Set} (x:term RadixScatterPairPorts.symbol A):rename i(rename pair_symbol x)=rename into_pair x.
Proof. revert x;fix IH 1;intros [j|s ws];[reflexivity|]. cbn [rename];rewrite map_map;f_equal;induction ws;cbn [map];[reflexivity|f_equal;auto]. Qed.
Lemma pair_graph {A:Set}(g:graph RadixScatterPairPorts.symbol A):place i(place pair_symbol g)=place into_pair g.
Proof. induction g;cbn [place];rewrite ?pair_twice,?IHg,?IHg1,?IHg2;reflexivity. Qed.
Lemma pair_rules a b : rules(into_pair a)(into_pair b)=option_map(place into_pair)(ptab a b).
Proof. unfold into_pair;rewrite table_in,RadixGatherPairPorts.pair_rules. destruct(ptab a b);[cbn;rewrite pair_graph|];reflexivity. Qed.
Lemma twice {A:Set} (x:term RadixPorts.symbol A):rename into_pair(rename Psort x)=rename sort x.
Proof. revert x;fix IH 1;intros [j|s ws];[reflexivity|]. cbn [rename];rewrite map_map;f_equal;induction ws;cbn [map];[reflexivity|f_equal;auto]. Qed.
Definition copied {A:Set} (x:literal RadixScatterPairPorts.symbol):term S A:=material(RadixOpenPorts.lit into_pair x).
Lemma copied_eq {A:Set} x: @copied A x=rename into_pair(material x). Proof. symmetry;apply lit_term. Qed.
Definition saved {A:Set} h f(sites_:list bytes)(o:term S A):term S A:=
 match indexed h sites_ with
 |Some d=>node(pair RadixScatterPairPorts.Begin)[copied(dir d);
     node(pair RadixScatterPairPorts.ToRank)[rename sort(RadixPorts.counter(2*f));o]]
 |None=>o end.
Definition pair_start {A:Set} f (t:layout) (o:term S A):=
 equation(rename sort(RadixPorts.tree(expand(pval t))))
   (node(pair RadixScatterPairPorts.Begin)[copied(dir(sites t));
   node(pair RadixScatterPairPorts.ToRank)[rename sort(RadixPorts.counter(2*f));o]]).
Lemma pair_trace {A:Set} f (t:layout) (o:term S A):RadixScatterPairPorts.fixed f t ->
 exists d w, RAMPortTrace.path pos rules (pair_start f t o)d w
 (scatter_start sort (2*f)(Some(pout t))o) /\ d<=4*height(pval t)+13+4*f /\ w+3<=(16+4*f)*leaves(pval t).
Proof.
 intro Uniform;destruct(RadixScatterPairPorts.execute Uniform)as [d [w [Go [D W]]]].
 set (cont:=node(pair RadixScatterPairPorts.ToRank)[rename sort(RadixPorts.counter(2*f));o]).
 pose proof (@installed _ _ into_pair ppos pos ptab rules pair_polar pair_rules
 _ _ _ RadixScatterPairPorts.look RadixScatterPairPorts.op RadixScatterPairPorts.response
 RadixScatterPairPorts.first RadixScatterPairPorts.second RadixScatterPairPorts.act RadixScatterPairPorts.join
 (@RadixScatterPairPorts.entered) ltac:(intros ? [] x;reflexivity) ltac:(intros ? [] l r;reflexivity)
 A _ _ _ _ cont Go) as T.
 change (RAMPortTrace.path pos rules (equation(copied(RadixScatterPairPorts.rows t))
 (node(pair RadixScatterPairPorts.Begin)[copied(dir(sites t));cont]))d w
 (equation(node(pair RadixScatterPairPorts.Done)[copied(RadixScatterPairPorts.packed(pout t))])cont)) in T.
 rewrite(@copied_eq A (RadixScatterPairPorts.rows t)),RadixScatterPairPorts.bank_sort,twice in T.
 rewrite(@copied_eq A (RadixScatterPairPorts.packed(pout t))),RadixScatterPairPorts.packed_sort,twice in T.
 exists(d+1),(w+1);split;[|lia]. eapply RAMPortTrace.link;[exact T|]. apply one,firing. unfold cont,pair,sort;cbn [encounter];rewrite !polar,table_in;reflexivity.
Qed.

Theorem finish_home {A:Set} h f input (rs:list rec)(o:term S A):
 0<length rs<=2^h -> Forall(RadixScatterPairPorts.width_ok f)rs ->
 Permutation (opt_contents input) (RadixScatter.addressed(Datatypes.S h)0(children(map pair_data rs))) ->
 exists u d w,indexed h rs=Some u /\
 RAMPortTrace.path pos rules
   (RadixScatter.scatter_start sort(Datatypes.S h)input (saved h f (map snd rs)o)) d w
   (RadixScatter.scatter_start sort(2*f)(Some(pout(assemble u)))o) /\
 d<=1+Datatypes.S h*(3*(opt_height input+Datatypes.S h)+4)+4*h+13+4*f /\
 w<=1+Datatypes.S h*(10*length rs+3)+(16+4*f)*length rs.
Proof.
 intros Cap Width P. set (vs:=map pair_data rs).
 assert (N:length vs=length rs) by (unfold vs;apply length_map).
 assert (K:length vs<=2^h) by lia.
 pose proof (@consecutive_siblings h input vs K P)as Shape. unfold vs in Shape;rewrite RadixScatterPairPorts.parent_rows in Shape.
 pose proof (RadixSortedRead.iter_shape (Datatypes.S h)input) as [Count Hgt];fold(RadixScatter.returned(Datatypes.S h)input)in Count.
 pose proof (@RadixScatter.addressed_count (Datatypes.S h)input (children vs) P) as Size;rewrite RadixScatterPairPorts.child_length in Size;unfold vs in Size;rewrite length_map in Size.
 pose proof(@RadixScatterPairPorts.trie_bound rec h (RadixScatterPairPorts.locate h 0 rs) [])as H;fold(indexed h rs)in H.
 assert (Good:Forall(RadixScatterPairPorts.width_ok f)(opt_contents(indexed h rs))).
 { apply RadixScatterPairPorts.trie_valid;intros k x X;apply (proj1(Forall_forall _ _) Width);eapply RadixScatterPairPorts.locate_in;exact X. }
 pose proof (@RadixScatterPairPorts.indexed_map _ _ h (@snd (RadixScatterPairPorts.child*RadixScatterPairPorts.child)bytes) rs)as Site.
 destruct(indexed h rs)as [u|]eqn:U.
 2:{ rewrite Shape in Count;cbn in Count;exfalso;pose proof(eq_trans Count Size) as Impossible;lia. }
 pose proof (eq_trans Site (f_equal (option_map(RadixSortedRead.rmap (@snd (RadixScatterPairPorts.child*RadixScatterPairPorts.child)bytes))) U)) as Site1;clear Site;rename Site1 into Site. cbn [option_map] in Shape,Site;cbn [opt_height] in H. cbn [opt_contents] in Good.
 destruct(RadixScatterPairPorts.source_shape u)as [V Sites]. rewrite <-V in Shape;pose proof (eq_trans Site (f_equal (@Some (rope bytes)) (eq_sym Sites))) as Site1; clear Site;rename Site1 into Site.
 pose proof (@RadixScatter.scatter_run S sort pos rules sort_polar sort_table
     A (Datatypes.S h) input (saved h f (map snd rs)o)) as [a [b [Run [D W]]]].
 rewrite Shape in Run;unfold RadixScatter.scatter_end,RadixPorts.bucket,RadixPorts.root in Run;
   cbn [option_map RadixPorts.get_tree] in Run.
 assert (Fields:RadixScatterPairPorts.fixed f(assemble u)).
 { unfold RadixScatterPairPorts.fixed;rewrite V,RadixSortedRead.mapped_contents,Forall_map.
   apply Forall_forall;intros [[x y]s] M;pose proof(proj1(Forall_forall _ _)Good _ M)as [L R].
   unfold pair_data,RadixScatterPairPorts.data;cbn [fst snd length] in *;lia. }
 destruct(@pair_trace A f(assemble u)o Fields)as [e [v [Finish [E F]]]].
 unfold pair_start in Finish.
 assert (Conn:saved h f(map snd rs)o=node(pair RadixScatterPairPorts.Begin)[copied(dir(sites(assemble u)));node(pair RadixScatterPairPorts.ToRank)[rename sort(RadixPorts.counter(2*f));o]]).
 { unfold saved;now rewrite Site. }

 assert (Done:RAMPortTrace.path pos rules
    (RadixScatter.scatter_start sort(Datatypes.S h)input(saved h f(map snd rs)o))(a+e)(b+v)
    (RadixScatter.scatter_start sort(2*f)(Some(pout(assemble u)))o)).
 { eapply RAMPortTrace.link;[exact Run|];rewrite Conn;exact Finish. }
 assert(He:height(pval(assemble u))=height u)by(rewrite V;apply RadixSortedRead.mapped_shape).
 assert(Kc:leaves(pval(assemble u))=length rs).
 { rewrite Shape in Count;cbn [opt_leaves] in Count. pose proof (RadixScatterPairPorts.counted(assemble u))as T;rewrite seq_length in T;pose proof(eq_trans(eq_sym T)(eq_trans Count Size));lia. }
 exists u,(a+e),(b+v);split;[reflexivity|];split;[exact Done|].
 rewrite He in E;rewrite Kc in F;rewrite Size in W;split;nia.
Qed.

Lemma guarded_prefix {A:Set} aw cw vw h cmp home val t (o:term S A):
 let xs:=seq_of t in let kw:=Datatypes.S aw in let G:=height t+kw in let K:=leaves t in let p:=Datatypes.S cw+vw in
 Forall (size_ok cw vw cmp val) xs ->
 map home(filter ask xs)=map(digits h)(seq 0(length(filter ask xs))) ->
 exists out d w,RadixScatterNextParallel.trail pos rules(start aw cw vw h cmp home val t o)d w (scatter_start sort h out o) /\
 Permutation(opt_contents out)(addressed h 0(RadixGatherPorts.values aw vw cmp val xs)) /\ opt_height out<=G /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7)) /\ w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3).
Proof.
 intros xs kw G K p Size Homes.
 destruct(@first_sort A aw cw vw h cmp home val t o) as [rt [d [w [First [Order [Count [Height [D W]]]]]]]].
 fold kw G K xs in Order,Count,Height,D,W. set (ps:=phases cw vw). set (u:=final ps(initial rt)).
 destruct (@collected_answers aw cw vw cmp home val xs rt Order Size) as [Spent Correct];fold ps u in Spent,Correct.
 destruct (@controller A ps rt h 0 o Spent) as [dc [wc [Middle [Dc Wc]]]];fold u in Middle.
 exists(collect u),(d+dc),(w+wc);split;[eapply RadixScatterNextParallel.append;[exact First|exact Middle]|]. split.
 - pose proof (@assign h home (response aw vw cmp val xs)(filter ask xs) 0 Homes) as E.
   change (map(fun q=>(home q,response aw vw cmp val xs q))(filter ask xs)=addressed h 0 (RadixGatherPorts.values aw vw cmp val xs)) in E.
   rewrite <-E;exact Correct.
 - split.
   + eapply Nat.le_trans;[apply pruned_height|]. unfold u;rewrite(proj1(final_shape ps(initial rt))),(proj1(initial_shape rt));exact Height.
   + assert (P:length ps=p) by (unfold ps,phases,p;rewrite length_app,!repeat_length;reflexivity).
     rewrite P in Dc,Wc;rewrite Count in Wc. split;apply Nat.add_le_mono;try assumption.
     * eapply Nat.le_trans;[exact Dc|];rewrite Nat.add_0_r.
       apply Nat.add_le_mono;[apply Nat.add_le_mono_r,Nat.mul_le_mono_l,Height|].
       apply Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Height.
     * rewrite(Nat.mul_comm 12 K);exact Wc.
Qed.
Lemma prefix {A:Set} aw cw vw h cmp home val t (o:term S A):
 let xs:=seq_of t in let kw:=Datatypes.S aw in let G:=height t+kw in let K:=leaves t in let p:=Datatypes.S cw+vw in
 Forall (size_ok cw vw cmp val) xs ->
 map home(filter ask xs)=map(digits h)(seq 0(length(filter ask xs))) ->
 exists out d w,RAMPortTrace.path pos rules(start aw cw vw h cmp home val t o)d w (scatter_start sort h out o) /\
 Permutation(opt_contents out)(addressed h 0(RadixGatherPorts.values aw vw cmp val xs)) /\ opt_height out<=G /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7)) /\ w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3).
Proof. intros xs kw G K p Size Homes;destruct (@guarded_prefix A aw cw vw h cmp home val t o Size Homes) as [out[d[w[R B]]]].
 exists out,d,w;split;[apply RadixScatterNextParallel.actual,R|exact B]. Qed.


Theorem verified_gather_pair {A:Set} aw cw f h cmp home val t (rs:list requests)(o:term S A):
 let xs:=seq_of t in let kw:=Datatypes.S aw in let G:=height t+kw in let K:=leaves t in let p:=Datatypes.S cw+f in
 let outcomes:=map(make_record aw f cmp val xs)rs in
 Forall(size_ok cw f cmp val)xs -> 0<length rs<=2^h -> filter ask xs=requested rs ->
 map home(filter ask xs)=map(digits(Datatypes.S h))(seq 0(length(filter ask xs))) ->
 exists u d w,indexed h outcomes=Some u /\
 RAMPortTrace.path pos rules(start aw cw f (Datatypes.S h) cmp home val t (saved h f(map snd rs)o)) d w
 (scatter_start sort(2*f)(Some(pout(assemble u)))o) /\
 d<=1+kw*(3*G+4)+(6*G+9+p*(6*G+7))+(1+Datatypes.S h*(3*(G+Datatypes.S h)+4)+4*h+13+4*f) /\
 w<=1+kw*(5*K+3)+(12*K+p*(10*K)+3)+(1+Datatypes.S h*(10*length rs+3)+(16+4*f)*length rs).
Proof.
 intros xs kw G K p outcomes Sizes Cap Qs Homes.
 assert (Len:length outcomes=length rs) by (unfold outcomes;apply length_map).
 assert (Sites:map snd outcomes=map snd rs) by (unfold outcomes;rewrite map_map;apply map_ext;reflexivity).
 assert (Correct:children(map pair_data outcomes)=RadixGatherPorts.values aw f cmp val xs)
   by(unfold outcomes,RadixGatherPorts.values;rewrite children_records,Qs;reflexivity).
 assert (Widths:Forall(RadixScatterPairPorts.width_ok f)outcomes).
 { unfold outcomes;rewrite Forall_map;apply Forall_forall;intros [[l r]s] _;split;
    apply (@child_width aw cw f cmp val xs);exact Sizes. }
 set (cont:=saved h f(map snd rs)o).
 destruct(@prefix A aw cw f (Datatypes.S h) cmp home val t cont Sizes Homes)as [outs [a [b [P [Perm [H [D W]]]]]]].
 fold kw G K p in H,D,W. fold xs in Perm;rewrite <-Correct in Perm.
 destruct(@finish_home A h f outs outcomes o ltac:(lia) Widths Perm)as [u [di [j [E [Run [Time Work]]]]]].
 rewrite Sites in Run;fold cont in Run;exists u,(a+di),(b+j);split;[exact E|];split;[eapply link;eassumption|].
 rewrite Len in Work. split;apply Nat.add_le_mono;try assumption.
 eapply Nat.le_trans;[exact Time|].
 apply Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.add_le_mono_r,Nat.add_le_mono_l,Nat.mul_le_mono_l,Nat.add_le_mono_r,Nat.mul_le_mono_l,Nat.add_le_mono_r,H.
Qed.
End Host.
Print Assumptions verified_gather_pair.
