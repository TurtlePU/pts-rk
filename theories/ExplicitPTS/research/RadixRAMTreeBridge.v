From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeRecode RadixRAMTreeReclaim RadixRAMTreeEntry RadixRAMTreeLoop RadixRAMTrie RadixRAMTreeReady RadixBackendStream RadixBackendWire RadixOrdinaryLift RadixPositiveErase RadixScatterNextLinearTrace.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Section Host.
Context {T:Set}(pol:T->bool)(ar:T->nat)(table_:T->T->option(graph@{Set Set Set Set} T nat)).
Variables (src:NetWords.head->T)(as_src:T->option NetWords.head)(ready ctx:T)(is_ready is_ctx:T->bool)(dst:RadixRAMTreeReclaim.label->T).
Let middle:=@RadixPositiveErase.label T.
Inductive label:Set:=Old(s:middle)|Move(c:RadixRAMTreeRecode.ctl)|Wake|Stored.
Definition base s:=Old(RadixPositiveErase.Old s).
Definition ctl s:=Old(RadixPositiveErase.Ctl s).
Definition circuit s:=base(dst s).
Definition recode s:=match s with RadixRAMTreeRecode.Input h=>base(src h)|RadixRAMTreeRecode.Output h=>circuit(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd h))|RadixRAMTreeRecode.Control k=>Move k end.
Definition pos k:=match k with Old s=>RadixPositiveErase.pos pol s|Move c=>RadixRAMTreeRecode.pos(RadixRAMTreeRecode.Control c)|_=>false end.
Definition aux k:=match k with Old s=>RadixPositiveErase.aux ar s|Move c=>RadixRAMTreeRecode.aux(RadixRAMTreeRecode.Control c)|Wake=>5|Stored=>4 end.
Definition fresh {A:Set} x ks:=@node label A x ks.
Definition v:=@var label nat.
Definition cleanup {A:Set} pt depth archive count bank synth ids sites(o:term label A):=RadixPositiveErase.batch ctl[pt;depth;archive;count](node Wake[bank;synth;ids;sites;o]).
Definition move {A:Set} bank synth ids sites(o:term label A):=equation bank(node(Move RadixRAMTreeRecode.Visit)[node Stored[synth;ids;sites;o]]).
Definition run {A:Set} bank synth ids sites(o:term label A):=equation(node(circuit(RadixRAMTreeEntry.job(RadixRAMTreeEntry.mem RadixBackendStream.native_ready)))[bank])(RadixBackendStream.push(map(fun s=>circuit(RadixRAMTreeEntry.job s))(RadixRAMTreeEntry.stacktags true))
 (node(circuit(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.New RadixRAMTreeLoop.Open)))[node(circuit(RadixRAMTreeReclaim.lift(RadixRAMTreeLoop.New RadixRAMTreeLoop.Ordinary)))[synth;ids;sites];node(circuit RadixRAMTreeReclaim.Close)[o]])).
Definition begin_:graph label nat:=cleanup(v 0)(v 1)(v 6)(v 7)(v 2)(v 3)(v 4)(v 5)(v 8).
Definition middle_table:=RadixPositiveErase.table pol ar table_ 10.
Definition extra p n:=match p,n with
 |Old(RadixPositiveErase.Old p),Old(RadixPositiveErase.Old n)=>if is_ready p && is_ctx n then Some begin_ else None
 |Old(RadixPositiveErase.Old p),Move k=>match as_src p with Some h=>option_map(place recode)(RadixRAMTreeRecode.table(RadixRAMTreeRecode.Input h)(RadixRAMTreeRecode.Control k))|None=>None end
 |Move p,Move n=>option_map(place recode)(RadixRAMTreeRecode.table(RadixRAMTreeRecode.Control p)(RadixRAMTreeRecode.Control n))
 |Move RadixRAMTreeRecode.Returned,Old(RadixPositiveErase.Ctl RadixPositiveErase.Erase)=>Some(RadixPositiveErase.template ctl 1)
 |Old(RadixPositiveErase.Ctl RadixPositiveErase.Done),Wake=>Some(move(v 0)(v 1)(v 2)(v 3)(v 4))
 |Move RadixRAMTreeRecode.Returned,Stored=>Some(run(v 0)(v 1)(v 2)(v 3)(v 4))|_,_=>None end.
Definition table p n:=match p,n with Old x,Old y=>match middle_table x y with Some z=>Some(place Old z)|None=>extra p n end|_,_=>extra p n end.
Lemma middle_hit p n g:middle_table p n=Some g->table(Old p)(Old n)=Some(place Old g). Proof. intro Hit;unfold table;now rewrite Hit. Qed.
Lemma base_hit p n g:table_ p n=Some g->table(base p)(base n)=Some(place base g).
Proof. intro Hit;assert(M:middle_table(RadixPositiveErase.Old p)(RadixPositiveErase.Old n)=Some(place (@RadixPositiveErase.Old T)g))by(change(option_map(place (@RadixPositiveErase.Old T))(table_ p n)=Some(place (@RadixPositiveErase.Old T)g));now rewrite Hit);unfold base;rewrite(@middle_hit _ _ _ M),place_twice;reflexivity. Qed.
Hypotheses (source_view:forall h,as_src(src h)=Some h)(source_inverse:forall p h,as_src p=Some h->p=src h)
 (source_p:forall h,pol(src h)=true)(source_a:forall h,ar(src h)=NetWords.arity h)
 (dest_p:forall s,pol(dst s)=RadixRAMTreeReclaim.pos s)(dest_a:forall s,ar(dst s)=RadixRAMTreeReclaim.aux s).
Lemma rc_pos s:pos(recode s)=RadixRAMTreeRecode.pos s. Proof. destruct s;[apply source_p|change(pol(dst(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd h)))=true);rewrite dest_p;reflexivity|reflexivity]. Qed.
Lemma rc_aux s:aux(recode s)=RadixRAMTreeRecode.aux s. Proof. destruct s;[apply source_a|change(ar(dst(RadixRAMTreeReclaim.trie(RadixRAMTrie.hd h)))=NetWords.arity h);rewrite dest_a;reflexivity|reflexivity]. Qed.
Lemma recode_hit p n g:RadixRAMTreeRecode.table p n=Some g->table(recode p)(recode n)=Some(place recode g).
Proof. destruct p as[h|h|k],n as[h0|h0|k0];try solve[destruct h||destruct k;try destruct k0;discriminate].
 - destruct h,k0;try discriminate;intros Z;injection Z as <-;cbn[table extra recode base];now rewrite source_view.
 - destruct k,k0;try discriminate;try destruct h;try destruct h0;try discriminate;intro Z;injection Z as <-;reflexivity. Qed.
Hypotheses (ready_p:pol ready=true)(ready_a:ar ready=3)(ctx_p:pol ctx=false)(ctx_a:ar ctx=6)
 (isr:forall p,is_ready p=true->p=ready)(isc:forall n,is_ctx n=true->n=ctx).
Definition well p n z cap:=pos p=true /\pos n=false /\Permutation(free_names z)(seq 0(aux p+aux n)) /\bound_linear z /\graph_arity aux z=true /\size z<=cap.
Lemma open_ok:well(base ready)(base ctx)begin_ 32.
Proof. unfold well,begin_,cleanup,RadixPositiveErase.batch,RadixPositiveErase.ran,RadixPositiveErase.opterm;cbn[pos aux RadixPositiveErase.pos RadixPositiveErase.aux base graph_arity term_arity length forallb];rewrite ready_p,ready_a,ctx_p,ctx_a;repeat split;try reflexivity;first[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia]. Qed.
Lemma wake_ok:well(ctl RadixPositiveErase.Done)Wake(move(v 0)(v 1)(v 2)(v 3)(v 4))32.
Proof. repeat split;try reflexivity;first[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia]. Qed.
Lemma additional_erase:well(Move RadixRAMTreeRecode.Returned)(ctl RadixPositiveErase.Erase)(RadixPositiveErase.template ctl 1)32.
Proof. unfold well;repeat split;try reflexivity;first[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia]. Qed.
Lemma run_ok:well(Move RadixRAMTreeRecode.Returned)Stored(run(v 0)(v 1)(v 2)(v 3)(v 4))32.
Proof. unfold well,run;cbn [graph_arity term_arity forallb length RadixRAMTreeEntry.stacktags RadixBackendStream.gates map app RadixBackendStream.push fold_right v];cbn[aux circuit base RadixPositiveErase.aux];rewrite !dest_a;
 repeat split;try reflexivity;first[apply conservation;reflexivity|apply internal_ok;reflexivity|cbn;lia|cbn[RadixBackendStream.push fold_right term_arity length forallb aux circuit base RadixPositiveErase.aux v];rewrite !dest_a;reflexivity]. Qed.
Lemma transfer_ok p n g:RadixRAMTreeRecode.table p n=Some g->well(recode p)(recode n)(place recode g)32.
Proof. intro Rule;destruct(@embedded _ _ recode RadixRAMTreeRecode.pos pos RadixRAMTreeRecode.aux aux RadixRAMTreeRecode.table 4 p n g rc_pos rc_aux RadixRAMTreeRecode.signature Rule)as[P[N[F[B[A V]]]]];unfold well;repeat split;auto;lia. Qed.
Lemma extra_ok p n g:extra p n=Some g->well p n g 32.
Proof. destruct p as[[p|pc]|k| |],n as[[n|nc]|j| |];cbn[extra];try discriminate.
 { destruct(is_ready p&&is_ctx n)eqn:S0;try discriminate;intro V;injection V as <-;apply andb_true_iff in S0 as[P N];rewrite(@isr _ P),(@isc _ N);apply open_ok. }
 { destruct(as_src p)as[h|]eqn:H;try discriminate;rewrite(@source_inverse _ _ H);destruct(RadixRAMTreeRecode.table(RadixRAMTreeRecode.Input h)(RadixRAMTreeRecode.Control j))as[z|]eqn:Z;try discriminate;intro G;injection G as <-;exact(@transfer_ok _ _ _ Z). }
 all:try solve[destruct pc;discriminate|destruct k;discriminate].
 all:try solve[destruct pc;try discriminate;intro H;injection H as <-;apply wake_ok].
 all:try solve[destruct k,nc;try discriminate;intro H;injection H as <-;apply additional_erase].
 all:try solve[destruct k;try discriminate;intro H;injection H as <-;apply run_ok].
 destruct k;match goal with |- _ ->well (Move ?k0)(Move ?j0) g 32=>change(option_map(place recode)(RadixRAMTreeRecode.table(RadixRAMTreeRecode.Control k0)(RadixRAMTreeRecode.Control j0))=Some g ->well (Move k0)(Move j0)g 32);destruct(RadixRAMTreeRecode.table(RadixRAMTreeRecode.Control k0)(RadixRAMTreeRecode.Control j0))as[z|]eqn:H;try discriminate;intro G;injection G as <-;exact(@transfer_ok _ _ _ H)end. Qed.
Theorem signature cap:rules_well_formed pol ar table_ cap->rules_well_formed pos aux table(Nat.max cap 32).
Proof. intros WF p n g Eq;unfold table in Eq;destruct p,n;try match type of Eq with context[middle_table ?a ?b]=>destruct(middle_table a b)as[z|]eqn:Z end;
 try solve[pose proof(@extra_ok _ _ _ Eq)as K;unfold well in K;intuition lia].
 injection Eq as <-;destruct(@embedded _ _ Old(RadixPositiveErase.pos pol)pos(RadixPositiveErase.aux ar)aux middle_table(Nat.max cap (S 10+1))_ _ z(fun _=>eq_refl)(fun _=>eq_refl)(@RadixPositiveErase.signature _ pol ar table_ 10 cap WF)Z)as[P[N[F[B[A Size]]]]];repeat split;try assumption;lia. Qed.
Lemma collect_template (k:middle):place Old(RadixPositiveErase.template(@RadixPositiveErase.Ctl T)(RadixPositiveErase.aux ar k))=RadixPositiveErase.template ctl(RadixPositiveErase.aux ar k).
Proof. generalize(RadixPositiveErase.aux ar k);intro n;unfold RadixPositiveErase.template,RadixPositiveErase.batch,RadixPositiveErase.ran,RadixPositiveErase.opterm;cbn [place rename map];f_equal;f_equal;f_equal;generalize(seq 0 n);induction l;[reflexivity|cbn[RadixPositiveErase.queue RadixPositiveErase.opterm map rename];now rewrite IHl]. Qed.
Lemma collect p:pos p=true->aux p<=10->table p(ctl RadixPositiveErase.Erase)=Some(RadixPositiveErase.template ctl(aux p)).
Proof. destruct p as[s|k| |];try discriminate;[intros P Ar|destruct k;try discriminate;reflexivity];assert(H:middle_table s(RadixPositiveErase.Ctl RadixPositiveErase.Erase)=Some(RadixPositiveErase.template(@RadixPositiveErase.Ctl T)(RadixPositiveErase.aux ar s)))by(apply RadixPositiveErase.collect_old;assumption);unfold ctl;rewrite(@middle_hit _ _ _ H),collect_template;reflexivity. Qed.
Lemma again:table(ctl RadixPositiveErase.Done)(ctl RadixPositiveErase.Pending)=Some(RadixPositiveErase.restart ctl). Proof. reflexivity. Qed.
Definition inlet {U:Set} pt depth bank synth ids sites archive count(o:term label U):=equation(node(base ready)[pt;depth;bank])(node(base ctx)[synth;ids;sites;archive;count;o]).
Hypotheses (source_ready:is_ready ready=true)(source_ctx:is_ctx ctx=true)(available:table_ ready ctx=None).
Lemma enter {U:Set} pt depth bank synth ids sites archive count(o:term label U):
 RadixBackendWire.path pos table(inlet pt depth bank synth ids sites archive count o)1 1(cleanup pt depth archive count bank synth ids sites o).
Proof. apply RadixBackendWire.one,RadixBackendWire.firing;unfold inlet;cbn[encounter];change(pos(base ready))with(pol ready);change(pos(base ctx))with(pol ctx);rewrite ready_p,ctx_p;unfold table,base;change(middle_table(RadixPositiveErase.Old ready)(RadixPositiveErase.Old ctx))with(option_map(place(@RadixPositiveErase.Old T))(table_ ready ctx));rewrite available;cbn[extra];rewrite source_ready,source_ctx;reflexivity. Qed.
Lemma discard {U:Set} pt depth archive count bank synth ids sites(o:term label U):let mem:=[pt;depth;archive;count]in forallb(RadixPositiveErase.owned pos aux 10)mem=true->exists n,
 RadixBackendWire.path pos table(cleanup pt depth archive count bank synth ids sites o)n n(move bank synth ids sites o) /\ n=1+2*fold_right Nat.add 0(map agents mem).
Proof. intros mem Clean;destruct(@RadixPositiveErase.retire label ctl pos aux table 10(fun _=>eq_refl)collect again U mem(node Wake[bank;synth;ids;sites;o])Clean)as[d[P Cost]];
 assert(W:forall g n h,@RadixScatterNextLinearTrace.line _ U pos table g n h->RadixBackendWire.path pos table g n n h)by(intros g n h Line;induction Line;[constructor|eapply RadixBackendWire.step with(v:=1);[apply RadixBackendWire.firing;eassumption|assumption]]);
 exists(d+1);split;[eapply RadixBackendWire.link;[apply W;exact P|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|lia]. Qed.
Definition wordtree {U:Set} t input:=@PRAMPortData.datum label (fun h=>recode(if input:bool then RadixRAMTreeRecode.Input h else RadixRAMTreeRecode.Output h)) U(fun _=>node(recode(if input then RadixRAMTreeRecode.Input NetWords.E else RadixRAMTreeRecode.Output NetWords.E))[])t.
Lemma literal {U:Set} tag b (f:unit->term label U)t:(forall h,tag h=(if b:bool then RadixRAMTreeRecode.Input h else RadixRAMTreeRecode.Output h))->sub_term f(rename recode(@RadixRAMTreeRecode.physical unit tag t))=wordtree t b.
Proof. intro Eq;unfold RadixRAMTreeRecode.physical,wordtree;induction t;cbn[PRAMPortData.datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3,?Eq;reflexivity. Qed.
Theorem live_bank {U:Set} w ws t pt depth synth ids sites archive count(o:term label U):let q:=length ws in let h:=Nat.log2_up q in let mem:=[pt;depth;archive;count]in
 Forall(fun x:list bool=>length x=w)ws->regular h t->NetWords.words t=map NetBits.stream ws++repeat Blank(2^h-q)->forallb(RadixPositiveErase.owned pos aux 10)mem=true->
 exists n,RadixBackendWire.path pos table(inlet pt depth(wordtree t true)synth ids sites archive count o)n n(run(wordtree t false)synth ids sites o) /\n<=25*(q+1)*(w+1)+2*fold_right Nat.add 0(map agents mem)+3.
Proof. intros q h mem Width Rg Rows Owned;destruct(@discard U pt depth archive count(wordtree t true)synth ids sites o Owned)as[i[A I0]];set(after:=node Stored[synth;ids;sites;o]);
 destruct(@RadixRAMTreeRecode.serial_bank unit w ws t(var tt)Width Rg Rows)as[j[B J0]];pose proof(@RadixOrdinaryLift.active _ _ unit U recode(fun _:unit=>after)RadixRAMTreeRecode.pos pos RadixRAMTreeRecode.table table rc_pos recode_hit _ _ _ _ B)as Trace;
 change(RadixBackendWire.path pos table(equation(sub_term(fun _:unit=>after)(rename recode(@RadixRAMTreeRecode.physical unit RadixRAMTreeRecode.Input t)))(node(Move RadixRAMTreeRecode.Visit)[after]))j j
 (equation(node(Move RadixRAMTreeRecode.Returned)[sub_term(fun _:unit=>after)(rename recode(@RadixRAMTreeRecode.physical unit RadixRAMTreeRecode.Output t))])after))in Trace;rewrite(@literal U RadixRAMTreeRecode.Input true _ t(fun _=>eq_refl)),(@literal U RadixRAMTreeRecode.Output false _ t(fun _=>eq_refl))in Trace;
 exists(1+(i+(j+1)));split;[eapply RadixBackendWire.link;[apply enter|];eapply RadixBackendWire.link;[exact A|];eapply RadixBackendWire.link;[exact Trace|apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity]|fold q in J0;unfold mem;cbv zeta in I0,J0;lia]. Qed.

End Host.
Print Assumptions live_bank.
Print Assumptions recode_hit.
Print Assumptions signature.
