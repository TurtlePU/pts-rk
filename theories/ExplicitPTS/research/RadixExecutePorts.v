From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixSeedFeed RadixSeedFeedNative RadixMasterPorts RadixMasterFeed RadixMasterHeader RadixSerialCatalogPorts RadixSliceHost RadixAtlasPorts RadixPositionPorts RadixScatterNextMaster RadixLevelHost RadixGatherSeedPorts RadixPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
(** A seed row is already a native unmarked rank lane. The packet packer
    builds its forks with the same native branch constructor. *)
Definition in_pack s:=RadixScatterNextMaster.Old(RadixScatterNextMaster.D.Old(RadixScatterNextMaster.L.Old(RadixScatterNextMaster.B.pack s))).
Definition is_pack s:=match s with RadixScatterNextMaster.Old(RadixScatterNextMaster.D.Old(RadixScatterNextMaster.L.Old(RadixScatterNextMaster.B.Old(RadixScatterNextMaster.D.T.Old x))))=>RadixScatterNextMaster.D.S.back RadixScatterNextMaster.D.S.unpack RadixScatterNextMaster.D.S.ppos RadixScatterNextMaster.D.S.pget x|_=>None end.
Lemma pack_refl s:is_pack(in_pack s)=Some s. Proof. apply RadixScatterNextMaster.D.S.pdec. Qed.
Lemma pack_exact x s:is_pack x=Some s->in_pack s=x.
Proof. unfold is_pack;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intro E;unfold in_pack,RadixScatterNextMaster.B.pack,RadixScatterNextMaster.B.shared;rewrite(RadixScatterNextMaster.D.S.prep _ E);reflexivity. Qed.
Lemma pack_pol s:RadixScatterNextMaster.positive(in_pack s)=RadixSeedFeed.P.positive s. Proof. apply RadixScatterNextMaster.D.S.ppol. Qed.
Lemma pack_aux s:RadixScatterNextMaster.arity(in_pack s)=RadixSeedFeed.P.arity s. Proof. apply RadixScatterNextMaster.D.S.parity. Qed.
Lemma pack_hit p n g:RadixSeedFeed.P.table p n=Some g->RadixScatterNextMaster.table(in_pack p)(in_pack n)=Some(place in_pack g).
Proof. intro E;pose proof(RadixScatterNextMaster.B.pk_hit _ _ E)as H;change(option_map(place RadixScatterNextMaster.Old)(option_map(place RadixScatterNextMaster.D.Old)(option_map(place RadixScatterNextMaster.L.Old)(RadixScatterNextMaster.B.table(RadixScatterNextMaster.B.pack p)(RadixScatterNextMaster.B.pack n))))=Some(place in_pack g));rewrite H;cbn [option_map];rewrite !place_twice;reflexivity. Qed.
Definition datum a:=match a with RadixSeedFeed.Nil=>RadixSliceHost.WordNil|RadixSeedFeed.Cons=>RadixSliceHost.WordCons|RadixSeedFeed.End=>RadixSliceHost.TokenEnd|RadixSeedFeed.Bit b=>RadixSliceHost.TokenBit b end.
Definition as_raw d:=match d with RadixSliceHost.WordNil=>Some RadixSeedFeed.Nil|RadixSliceHost.WordCons=>Some RadixSeedFeed.Cons|RadixSliceHost.TokenEnd=>Some RadixSeedFeed.End|RadixSliceHost.TokenBit b=>Some(RadixSeedFeed.Bit b)|_=>None end.
Definition row s:=RadixSerialCatalogPorts.inst(RadixAtlasPorts.Old(RadixSliceHost.inst s)).
Definition token a:=RadixSerialCatalogPorts.Front(RadixSerialCatalogPorts.fin(RadixPositionPorts.Old(RadixSliceHost.old_head(datum a)))).
Lemma row_token a:row(RadixSeedFeedNative.raw_tag a)=token a. Proof. destruct a;reflexivity. Qed.
Definition source_view x:=match x with RadixSerialCatalogPorts.Front s=>match RadixSerialCatalogPorts.fout s with Some(RadixPositionPorts.Old k)=>match RadixSliceHost.old_view k with Some d=>option_map RadixSeedFeed.Tok(as_raw d)|None=>None end|_=>None end
 |RadixSerialCatalogPorts.Back s=>match RadixMasterFeed.sort_view (RadixSerialCatalogPorts.Back s)with Some RadixPorts.EndKey=>Some(RadixSeedFeed.G false)|Some(RadixPorts.Digit false)=>Some(RadixSeedFeed.G true)|_=>None end end.
Lemma raw_decode a:source_view(token a)=Some(RadixSeedFeed.Tok a).
Proof. change(match RadixSliceHost.old_view(RadixSliceHost.old_head(datum a))with Some d=>option_map RadixSeedFeed.Tok(as_raw d)|None=>None end=Some(RadixSeedFeed.Tok a));rewrite RadixSliceHost.old_reflect;destruct a;reflexivity. Qed.
Definition gauge b:=RadixMasterFeed.src(if b:bool then RadixPorts.Digit false else RadixPorts.EndKey).
Lemma gauge_decode b:source_view(gauge b)=Some(RadixSeedFeed.G b). Proof. destruct b;reflexivity. Qed.
Section Host.
Variable b:nat.
Inductive label:Set:=Old(a:RadixMasterPorts.label b)|Seed(c:RadixSeedFeed.cmd)|Open|Resources|Advance.
Definition master s:=Old(@RadixMasterPorts.Native b s).
Definition source s:=Old(RadixMasterPorts.feed s).
Definition native s:=master(RadixScatterNextMaster.native s).
Definition raw s:=source(@RadixMasterFeed.Front b (row s)).
Definition seed s:=match s with RadixSeedFeed.From a=>source(@RadixMasterFeed.Front b (token a))|RadixSeedFeed.Gauge bit=>source(@RadixMasterFeed.Front b (gauge bit))|RadixSeedFeed.Pack a=>master(in_pack a)|RadixSeedFeed.C c=>Seed c|RadixSeedFeed.Boot=>native(RadixLevelHost.Init RadixGatherSeedPorts.Boot)end.
Definition pos k:=match k with Old s=>RadixMasterPorts.pos s|Seed c=>RadixSeedFeed.positive(RadixSeedFeed.C c)|Resources=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixMasterPorts.aux s|Seed c=>RadixSeedFeed.arity(RadixSeedFeed.C c)|Open=>5|Resources=>14|Advance=>0 end.
Lemma seed_pol s:pos(seed s)=RadixSeedFeed.positive s.
Proof. destruct s as[a|v|s|c|];[destruct a;reflexivity|destruct v;reflexivity|apply pack_pol|reflexivity|reflexivity]. Qed.
Lemma seed_aux s:aux(seed s)=RadixSeedFeed.arity s.
Proof. destruct s as[a|v|s|c|];[destruct a;reflexivity|destruct v;reflexivity|apply pack_aux|reflexivity|reflexivity]. Qed.
Lemma source_pol x:pos(source x)=RadixMasterFeed.pos x. Proof. apply RadixMasterPorts.pol. Qed.
Lemma master_pol x:pos(master x)=RadixScatterNextMaster.positive x. Proof. reflexivity. Qed.
Lemma aligned x:source(@RadixMasterFeed.Native b x)=master(RadixMasterPorts.slot x). Proof. reflexivity. Qed.
Definition v:=@var label nat.
(** The last atlas job retains the program, package and both width gauges.
    The second contraction opens the nine fields retained by the serial
    reader. The next control can then select its first operand. *)
Definition collect:graph label nat:=equation(v 5)(node Open[v 0;v 1;v 2;v 3;v 4]).
Definition unpack:graph label nat:=equation(node Resources[v 9;v 10;v 11;v 12;v 13;v 0;v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8])(node Advance[]).
Definition splice (p n:RadixMasterPorts.label b):=match n,p with @RadixMasterPorts.Source _ (@RadixMasterFeed.C _ RadixMasterFeed.Run),@RadixMasterPorts.Native _ (RadixScatterNextMaster.Ctl RadixScatterNextMaster.Compiled)=>Some collect|_,_=>None end.
Definition decoded x:=match x with
 |Old(@RadixMasterPorts.Source _ (@RadixMasterFeed.Front _ y))=>source_view y
 |Old(@RadixMasterPorts.Native _ m)=>match is_pack m with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some RadixSeedFeed.Zero|Some(RadixSeedFeed.P.Sort(RadixPorts.Digit true))=>Some RadixSeedFeed.One|Some(RadixSeedFeed.P.Cmd(RadixSeedFeed.P.Done b))=>Some(RadixSeedFeed.Done b)|_=>None end
 |Seed RadixSeedFeed.Sized=>Some RadixSeedFeed.Wrote|Seed RadixSeedFeed.ListReady=>Some RadixSeedFeed.Rows|Seed RadixSeedFeed.Changed=>Some RadixSeedFeed.Changed_|_=>None end.
Lemma decodes x:decoded(seed(RadixSeedFeed.tag x))=Some x.
Proof. destruct x as[a|v| | |v| | |].
 - apply raw_decode.
 - apply gauge_decode.
 - change(match is_pack(in_pack(RadixSeedFeed.P.Sort RadixPorts.EndKey))with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some RadixSeedFeed.Zero|Some(RadixSeedFeed.P.Sort(RadixPorts.Digit true))=>Some RadixSeedFeed.One|Some(RadixSeedFeed.P.Cmd(RadixSeedFeed.P.Done b))=>Some(RadixSeedFeed.Done b)|_=>None end=Some RadixSeedFeed.Zero);now rewrite pack_refl.
 - change(match is_pack(in_pack(RadixSeedFeed.P.Sort(RadixPorts.Digit true)))with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some RadixSeedFeed.Zero|Some(RadixSeedFeed.P.Sort(RadixPorts.Digit true))=>Some RadixSeedFeed.One|Some(RadixSeedFeed.P.Cmd(RadixSeedFeed.P.Done b))=>Some(RadixSeedFeed.Done b)|_=>None end=Some RadixSeedFeed.One);now rewrite pack_refl.
 - change(match is_pack(in_pack(RadixSeedFeed.P.Cmd(RadixSeedFeed.P.Done v)))with Some(RadixSeedFeed.P.Sort RadixPorts.EndKey)=>Some RadixSeedFeed.Zero|Some(RadixSeedFeed.P.Sort(RadixPorts.Digit true))=>Some RadixSeedFeed.One|Some(RadixSeedFeed.P.Cmd(RadixSeedFeed.P.Done b))=>Some(RadixSeedFeed.Done b)|_=>None end=Some(RadixSeedFeed.Done v));now rewrite pack_refl.
 - reflexivity.
 - reflexivity.
 - reflexivity. Qed.
Lemma source_exact y key:source_view y=Some key->seed(RadixSeedFeed.tag key)=source(@RadixMasterFeed.Front b y).
Proof. destruct y as[x|x];cbn[source_view].
 - destruct(RadixSerialCatalogPorts.fout x)as[[h| | ]|]eqn:E;try discriminate;destruct(RadixSliceHost.old_view h)as[d|]eqn:D;try discriminate;pose proof(RadixSerialCatalogPorts.fin_exact _ E)as V;pose proof(RadixSliceHost.old_exact _ D)as W.
   destruct d;try discriminate;intro T;inversion T;subst;reflexivity.
 - destruct(RadixMasterFeed.sort_view(RadixSerialCatalogPorts.Back x))as[a|]eqn:E;try discriminate;pose proof(RadixMasterFeed.sort_exact _ E)as V;destruct a;try discriminate;try destruct b0;try discriminate;intros T;inversion T;subst;rewrite <-V;reflexivity. Qed.
Lemma exact_label x key:decoded x=Some key->seed(RadixSeedFeed.tag key)=x.
Proof. destruct x as[[x|m]|c| | |];try discriminate.
 - destruct x as[y| | | | ];try discriminate;apply source_exact.
 - cbn [decoded];destruct(is_pack m)as[[a|c]|]eqn:E;try discriminate;apply pack_exact in E;destruct a||destruct c;try discriminate;try destruct b0;try discriminate;intros H;inversion H;subst;reflexivity.
 - destruct c;try discriminate;intros H;inversion H;reflexivity. Qed.
Definition table x y:option(graph label nat):=match y with
 |Old n=>match x with Old p=>match RadixMasterPorts.table p n with Some g=>Some(place Old g)|None=>splice p n end|_=>None end
 |Seed c=>match decoded x with Some k=>option_map(place seed)(RadixSeedFeed.extra k c)|None=>None end
 |Open=>match x with Old(@RadixMasterPorts.Source _ (@RadixMasterFeed.C _ RadixMasterFeed.Held))=>Some unpack|_=>None end|_=>None end.
Lemma old_hit p n g:RadixMasterPorts.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. unfold table;intros ->;reflexivity. Qed.
Lemma source_hit p n g:RadixMasterFeed.table p n=Some g->table(source p)(source n)=Some(place source g).
Proof. intro E;pose proof(old_hit _ _ (RadixMasterPorts.inherited _ _ E))as T;rewrite place_twice in T;exact T. Qed.
Lemma master_table p n:table(master p)(master n)=option_map(place master)(RadixScatterNextMaster.table p n).
Proof. unfold master,table;rewrite RadixMasterPorts.master;destruct(RadixScatterNextMaster.table p n);[cbn;rewrite place_twice;reflexivity|reflexivity]. Qed.
Lemma native_table p n:table(native p)(native n)=option_map(place native)(RadixLevelHost.table p n).
Proof. unfold native;rewrite master_table;change(option_map(place master)(option_map(place RadixScatterNextMaster.Old)(option_map(place RadixScatterNextMaster.D.Old)(RadixScatterNextMaster.L.table(RadixScatterNextMaster.L.core(RadixScatterNextMaster.D.K.Core p))(RadixScatterNextMaster.L.core(RadixScatterNextMaster.D.K.Core n)))))=option_map(place(fun x=>master(RadixScatterNextMaster.native x)))(RadixLevelHost.table p n)).
 rewrite RadixScatterNextMaster.L.core_table;change(option_map(place master)(option_map(place RadixScatterNextMaster.Old)(option_map(place RadixScatterNextMaster.D.Old)(option_map(place RadixScatterNextMaster.L.core)(option_map(place RadixScatterNextMaster.D.K.Core)(RadixLevelHost.table p n)))))=option_map(place(fun x=>master(RadixScatterNextMaster.native x)))(RadixLevelHost.table p n)).
 destruct(RadixLevelHost.table p n);cbn[option_map];[rewrite !place_twice|];reflexivity. Qed.
Lemma native_run {A:Set}(g z:graph RadixLevelHost.symbol A)d w:RAMPortTrace.path RadixLevelHost.positive RadixLevelHost.table g d w z->RAMPortTrace.path pos table(place native g)d w(place native z).
Proof. intro Run;induction Run;[apply idle|eapply RAMPortTrace.step;[apply(@disjoint_round _ _ native _ _ _ _ (fun _=>eq_refl)native_table);eassumption|assumption]]. Qed.
Lemma seed_hit p n g:RadixSeedFeed.table p n=Some g->table(seed p)(seed n)=Some(place seed g).
Proof. destruct n as[a|v|n|c|];try discriminate.
 - destruct p as[a|v|p|w|];try discriminate;lazymatch goal with |- _ -> ?rhs=>change(option_map(place RadixSeedFeed.Pack)(RadixSeedFeed.P.table p n)=Some g->rhs)end;destruct(RadixSeedFeed.P.table p n)as[z|]eqn:E;try discriminate;intro H;injection H as <-;change(table(master(in_pack p))(master(in_pack n))=Some(place seed(place RadixSeedFeed.Pack z)));rewrite master_table,(pack_hit _ _ E),place_twice;cbn [option_map];rewrite place_twice;reflexivity.
 - lazymatch goal with |- _ -> ?rhs=>change(match RadixSeedFeed.decode p with Some k=>RadixSeedFeed.extra k c|None=>None end=Some g->rhs)end;destruct(RadixSeedFeed.decode p)as[k|]eqn:E;try discriminate;apply RadixSeedFeed.decoded in E;subst p.
   intro H;change(match decoded(seed(RadixSeedFeed.tag k))with Some k=>option_map(place seed)(RadixSeedFeed.extra k c)|None=>None end=Some(place seed g));rewrite decodes,H;reflexivity. Qed.
Definition checked p n g:=pos p &&negb(pos n)&&conserved(free_names g)(seq 0(aux p+aux n))&&bound_ok g&&graph_arity aux g&&(size g<=?24).
Definition valid p n g:=pos p=true /\ pos n=false /\ Permutation.Permutation(free_names g)(seq 0(aux p+aux n)) /\ bound_linear g /\ graph_arity aux g=true /\ size g<=24+S b.
Lemma checked_valid p n g:checked p n g=true->valid p n g.
Proof. unfold checked,valid;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le;intros[[[[[L N] F0] Bd] A] Z];repeat split;auto using conservation,internal_ok;lia. Qed.
Lemma splice_ok p n g:splice p n=Some g->valid(Old p)(Old n)g.
Proof. unfold splice;repeat match goal with |-context[match ?s with _=>_ end]=>destruct s end;try discriminate;intros H;injection H as <-;apply checked_valid;reflexivity. Qed.
Lemma native_tag k:RadixSeedFeed.decode(RadixSeedFeed.tag k)=Some k. Proof. destruct k;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table(24+S b).
Proof. intros x y g E;destruct y as[n|c| | |];try discriminate.
 - destruct x as[p| | | |];try discriminate;cbn [table]in E;destruct(RadixMasterPorts.table p n)as[z|]eqn:R;[|apply splice_ok,E]. injection E as <-.
   destruct(@embedded _ _ Old (@RadixMasterPorts.pos b) pos (@RadixMasterPorts.aux b) aux (@RadixMasterPorts.table b)(24+S b)p n z(fun _=>eq_refl)(fun _=>eq_refl)(@RadixMasterPorts.signature b)R)as[L[N[K1[K2[K3 Z]]]]];repeat split;assumption.
 - cbn [table]in E;destruct(decoded x)as[k|]eqn:Q;try discriminate;apply exact_label in Q;subst x;destruct(RadixSeedFeed.extra k c)as[z|]eqn:R;try discriminate;injection E as <-.
   assert(Src:RadixSeedFeed.table(RadixSeedFeed.tag k)(RadixSeedFeed.C c)=Some z)by(unfold RadixSeedFeed.table;now rewrite native_tag).
   destruct(@embedded _ _ seed RadixSeedFeed.positive pos RadixSeedFeed.arity aux RadixSeedFeed.table 7(RadixSeedFeed.tag k)(RadixSeedFeed.C c)z seed_pol seed_aux RadixSeedFeed.signature Src)as[L[N[K1[K2[K3 Z]]]]];repeat split;try assumption;lia.
 - cbn [table]in E;repeat match type of E with context[match ?s with _=>_ end]=>destruct s end;try discriminate;injection E as <-;apply checked_valid;reflexivity. Qed.
End Host.
Print Assumptions signature.
Print Assumptions master_table.
Print Assumptions seed_hit.
