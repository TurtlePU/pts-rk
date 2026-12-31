From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Lia setoid_ring.ArithRing.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixOrder RadixPorts
  SparseViewNames RadixOccurrenceGroups RadixLookup RadixLevelGather RadixConnectedLookup
  RadixSortedRead RadixPreparePorts RadixReadPorts.
Import ListNotations.
Set Implicit Arguments.

Definition fill (width:nat) (bs:bytes) := bs ++ repeat false (width-length bs).
Definition value_width old := fold_right Nat.max 0
  (map (fun p:site*nat=>length(numeral(snd p))) old).
Definition packet_width f h old := S (aw f)+Nat.max h (value_width old).

Lemma fill_length width bs : length bs<=width -> length(fill width bs)=width.
Proof. unfold fill;rewrite length_app,repeat_length;lia. Qed.
Lemma zero_tail n : number(repeat false n)=0.
Proof. induction n;[reflexivity|cbn;rewrite IHn;reflexivity]. Qed.
Lemma number_padded_suffix width bs k : number(skipn k (fill width bs))=number(skipn k bs).
Proof.
  assert (Z:forall n i,number(skipn i (repeat false n))=0).
  { induction n;intros [|i];try reflexivity;[apply zero_tail|apply IHn]. }
  unfold fill;rewrite skipn_app,number_app,Z;lia.
Qed.
Lemma source_padding f width v : source_name f (option_map (fill width) v)=source_name f v.
Proof. destruct v;[apply number_padded_suffix|reflexivity]. Qed.

Lemma write_size f a : length(write f a)=S(aw f)+length(numeral(snd a)).
Proof. unfold write;cbn [length];now rewrite length_app,bits_length. Qed.
Lemma query_size f h i s : length(query f h i s)=S(aw f)+h.
Proof. unfold query;cbn [length];now rewrite length_app,bits_length,digits_length. Qed.
Lemma value_size old a : In a old -> length(numeral(snd a))<=value_width old.
Proof. induction old;[contradiction|];intros [<-|I];unfold value_width in *;cbn [map fold_right];[lia|specialize(IHold I);lia]. Qed.
Lemma packet_sizes f h old qs :
  Forall (fun bs=> S(aw f)<=length bs<=packet_width f h old) (packets f h old qs).
Proof.
  unfold packets;apply Forall_app;split.
  - apply Forall_rev,Forall_forall;intros x I;apply in_map_iff in I as [a [<- I]].
    rewrite write_size;pose proof (value_size _ _ I);unfold packet_width;lia.
  - generalize 0;induction qs;intro i;cbn [queries];constructor;[|apply IHqs].
    rewrite query_size;unfold packet_width;lia.
Qed.

Lemma key_padding w width x : S w<=length x ->
  RadixLookup.key w (fill width x)=RadixLookup.key w x.
Proof. intro L;unfold RadixLookup.key,fill;rewrite firstn_app;replace (S w-length x) with 0 by lia;apply app_nil_r. Qed.
Lemma address_padding w width x : S w<=length x ->
  address w (fill width x)=address w x.
Proof.
  destruct x as [|b xs];intro L;[cbn in L;lia|].
  unfold address,fill;cbn [app tl];rewrite firstn_app.
  replace (w-length xs) with 0 by (cbn [length] in L;lia);now rewrite app_nil_r.
Qed.
Lemma ask_padding width x : 0<length x -> ask(fill width x)=ask x.
Proof. destruct x;cbn;intros;lia || reflexivity. Qed.
Lemma padded_home f h width i s : i<2^h ->
  home_number (aw f) h (fill width (query f h i s))=i.
Proof.
  intro I;unfold home_number,fill,query;cbn [List.app skipn].
  rewrite <-app_assoc,drop_bits,firstn_app,digits_length,Nat.sub_diag,firstn_O,app_nil_r.
  rewrite firstn_all2 by (rewrite digits_length;lia);now apply digits_number.
Qed.

Lemma filtered_padding w width k xs :
  Forall (fun x=> S w<=length x) xs ->
  filter (fun x=>code w x =? k) (map (fill width) xs)=
  map (fill width) (filter (fun x=>code w x =? k) xs).
Proof.
  induction 1;[reflexivity|]. cbn [map filter].
  assert (E:code w (fill width x)=code w x) by (unfold code,value;now rewrite key_padding). rewrite E.
  destruct (code w x =? k);cbn [map];now rewrite IHForall.
Qed.
Lemma last_map {A B} (f:A->B) xs : last_item(map f xs)=option_map f (last_item xs).
Proof. unfold last_item;rewrite <- map_rev;destruct (rev xs);reflexivity. Qed.

(** The maximal carried write is preserved by zero extension, including
    no eligible write and ties at the greatest address. *)
Lemma predecessor_padding w width xs a : Forall (fun x=>S w<=length x) xs ->
  predecessor w (map (fill width) xs) a=option_map (fill width) (predecessor w xs a).
Proof.
  intro Sizes;unfold predecessor.
  assert (Eligible : filter (eligible w a) (map (fill width) xs)=
                        map (fill width) (filter (eligible w a) xs)).
  { induction Sizes;[reflexivity|];cbn [map filter].
    assert (E:eligible w a (fill width x)=eligible w a x) by
      (unfold eligible;rewrite ask_padding by lia;now rewrite address_padding).
    rewrite E;destruct (eligible w a x);cbn [map];now rewrite IHSizes. }
  rewrite Eligible. assert (Max:highest w (map (fill width) (filter (eligible w a) xs)) =
                                  highest w (filter (eligible w a) xs)).
  { unfold highest;f_equal;rewrite map_map;apply map_ext_in;intros x H.
    apply filter_In in H as [I _];apply address_padding;now apply (proj1 (Forall_forall _ _) Sizes). }
  rewrite Max,filtered_padding by exact Sizes;apply last_map.
Qed.

Lemma request_in f h qs : forall start i s, nth_error qs i=Some s ->
  In (query f h (start+i) s) (queries f h start qs).
Proof. induction qs;intros start [|i] s E;try discriminate;cbn [queries].
  - injection E as <-;rewrite Nat.add_0_r;now left.
  - right;replace (start+S i) with (S start+i) by lia;now apply IHqs.
Qed.

Definition fitted_bank f h old qs :=
 let xs:=packets f h old qs in let width:=packet_width f h old in
 pack_rows (Nat.log2_up(S(length xs))) (map (fill width) xs).
Lemma fitted_contents f h old qs :
 opt_contents(fitted_bank f h old qs)=map (fill (packet_width f h old)) (packets f h old qs).
Proof. unfold fitted_bank;apply pack_rows_contents;rewrite length_map;apply Nat.lt_le_incl,home_space. Qed.

Lemma packets_nonempty f h old qs : qs<>[] -> packets f h old qs<>[].
Proof. unfold packets;intros Q E;apply app_eq_nil in E as [_ E];destruct qs;congruence || discriminate. Qed.

Definition gather_trace {A:Set} (o:term RadixPreparePorts.symbol A) old qs
    (t:rope bytes) (planes:list RadixScan.bank) d c :=
 let f:=field old qs in let h:=homes qs in let w:=aw f in let kw:=S w in
 let width:=packet_width f h old in let ps:=packets f h old qs in
 let G:=Nat.log2_up(S(length ps))+kw in
 fitted_bank f h old qs=Some t /\
  RAMPortTrace.path RadixPreparePorts.positive RadixPreparePorts.table
   (physical_input (key_for w) kw (rmap record t) o) d c (ret (vec planes) o) /\
  d<=1+kw*(3*G+4)+(G+1)*(3*width+10)+2+(width+1)*(6*G+5) /\
  c<=1+kw*(5*length ps+3)+length ps*(12*width+21)+2 /\
  forall i s,nth_error qs i=Some s ->
    let q:=query f h i s in let padded:=fill width q in
    exists before after, sorted w (map (fill width) ps)=before++padded::after /\
    let carried:=read_lane width planes (length before) in
    carried=option_map (fill width) (predecessor w ps (address w q)) /\
    source_name f (check_source true w 0 padded carried)=read_name old s /\
    home_number w h padded=i.

Definition connected_gather {A:Set} (o:term RadixPreparePorts.symbol A) old qs :=
  exists t planes d c, gather_trace o old qs t planes d c.

Theorem verified_padded_gather {A:Set} (o:term RadixPreparePorts.symbol A) old qs :
 qs<>[] -> connected_gather o old qs.
Proof.
  intro Q;unfold connected_gather,gather_trace;cbv zeta.
  set (f:=field old qs). set (h:=homes qs). set (w:=aw f).
  set (width:=packet_width f h old). set (ps:=packets f h old qs).
  pose proof (@fitted_contents f h old qs) as Rows;fold width ps in Rows.
  assert (Nonempty:ps<>[]) by (apply packets_nonempty;exact Q).
  destruct (fitted_bank f h old qs) as [t|] eqn:Bank.
  2:{ cbn [opt_contents] in Rows;symmetry in Rows;apply map_eq_nil in Rows;contradiction. }
  cbn [opt_contents] in Rows.
  pose proof (@packet_sizes f h old qs) as Bounds;fold w ps width in Bounds.
  assert (Min:Forall (fun x=>1+w<=length x) ps).
  { eapply Forall_impl;[|exact Bounds];cbn;tauto. }
  assert (Max:Forall (fun x=>length x=width) (RadixPartition.seq_of t)).
  { rewrite Rows,Forall_map;eapply Forall_impl;[|exact Bounds];intros x [_ U];now apply fill_length. }
  destruct (@verified_lookup A w width t o Max) as [planes [d [c [Path [D [C Read]]]]]].
  exists t,planes,d,c;split;[reflexivity|];split;[exact Path|].
  assert (H:RadixPartition.height t<=Nat.log2_up(S(length ps))).
  { pose proof (@pack_rows_height bytes (Nat.log2_up(S(length ps))) (map (fill width) ps)) as H.
    change (opt_height(fitted_bank f h old qs)<=Nat.log2_up(S(length ps))) in H;rewrite Bank in H;exact H. }
  assert (K:RadixPartition.leaves t=length ps) by (rewrite <-seq_length,Rows,length_map;reflexivity).
  split.
  - eapply Nat.le_trans;[exact D|].
    assert (L: RadixPartition.height t+S w<=Nat.log2_up(S(length ps))+S w) by lia.
    repeat first [apply Nat.le_refl | apply Nat.add_le_mono | apply Nat.mul_le_mono | exact H | exact L];try lia.
  - split;[rewrite <-K;exact C|].
    intros i s I;set (q:=query f h i s);set (p:=fill width q).
    assert (InQ:In q ps).
    { unfold ps,packets;apply in_or_app;right;exact (@request_in f h qs 0 i s I). }
    assert (Small:S w<=length q) by (now apply (proj1 (Forall_forall _ _) Min)).
    assert (Member:In p (sorted w (map (fill width) ps))).
    { eapply Permutation_in;[apply RadixOrder.sorted_permutation|now apply in_map]. }
    apply in_split in Member as [before [after E]].
    exists before,after;split;[exact E|].
    assert (Eraw:sorted w (RadixPartition.seq_of t)=before++p::after) by (rewrite Rows;exact E).
    assert (Ask:ask p=true) by (unfold p;rewrite ask_padding by lia;reflexivity).
    destruct (Read before p after Eraw Ask) as [Pred [Exact _]].
    change (read_lane width planes (length before)=predecessor w (RadixPartition.seq_of t) (address w p)) in Pred.
    specialize (Exact 0).
    change (check_source true w 0 p (read_lane width planes(length before)) =
      last_item(filter (fun x=>code w x =? 2*address w p) (RadixPartition.seq_of t))) in Exact.
    rewrite Rows in Pred,Exact.
    assert (Addr:address w p=address w q) by (unfold p;now apply address_padding).
    rewrite Addr,predecessor_padding in Pred by exact Min. split;[exact Pred|].
    split.
    + rewrite Exact,Addr,filtered_padding by exact Min. rewrite last_map,source_padding,<-exact_read with (fw:=0).
      apply exact_query.
      * apply Forall_forall;intros x X;apply member_fits,in_or_app;left;now apply in_map.
      * apply member_fits,in_or_app;right;now apply nth_error_In in I.
    + apply padded_home. assert (i<length qs) by (apply nth_error_Some;congruence).
      eapply Nat.lt_trans;[eassumption|apply home_space].
Qed.

Definition level_requests data vs w :=
 destinations data vs w (sites data vs (2*w)).

Lemma level_requests_nonempty data vs w : level_requests data vs w<>[].
Proof. unfold level_requests,destinations,sites;cbn [length seq map List.app flat_map];discriminate. Qed.

(** The actual preceding table and both resolved child addresses are
    computed by the same level recursion as the rest of the catalog. *)
Corollary connected_level_gather {A:Set} (o:term RadixPreparePorts.symbol A) data pad vs j :
  connected_gather o (gathered_levels data pad vs j) (level_requests data vs (2^j)).
Proof. apply verified_padded_gather,level_requests_nonempty. Qed.

From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals PRAMNames NetBits RecordCodec CompactRecords RAMPreparedFile.
From PTSrk.ExplicitPTS.research Require Import RadixCatalog RadixCatalogCost RadixOperands RadixLevel SparseSeams OccurrenceViews AdaptiveMarker.

(** Widths of concrete sparse-directory coordinates. A coarse quadratic
    bound on the extent already gives logarithmic coordinate fields. *)
Definition max_piece m (v:view) := Forall (fun p:SparseViewNames.piece=>snd p<=m) v.
Lemma roots_bounded t : forall start cap, start+size t<=cap ->
 Forall (fun p:tree*nat=>snd p<=cap) (roots t start).
Proof. induction t;intros start cap B;cbn [roots];constructor;cbn [size snd] in *;try lia;try constructor.
 apply Forall_app;split;[apply IHt1|apply IHt2];lia. Qed.
Lemma hit_bounds cap rs : Forall (fun p:tree*nat=>snd p<=cap) rs ->
 Forall (fun g:tree*list nat=>Forall (fun i=>i<=cap)(snd g)) (group_roots rs).
Proof.
  induction 1 as [|[t i] rs B R IH];[constructor|]. cbn [group_roots];cbn [snd] in B.
  induction IH as [|[u hits] gs Hs G IG];cbn [insert_hit].
  - repeat constructor;exact B.
  - destruct (tree_eq t u);constructor;cbn [snd] in *;auto using Forall_cons.
Qed.
Lemma pieces_bounded cap pin n hits : 0<cap -> Forall (fun i=>i<=cap) hits ->
 forall start limit,limit<=cap -> max_piece cap (OccurrenceViews.pieces pin n start limit hits).
Proof.
 intros P H;induction H;intros start limit L;cbn [OccurrenceViews.pieces];
   repeat apply Forall_cons;cbn [snd];try lia;auto using Forall_nil.
 apply IHForall,L.
Qed.
Lemma bundle_bounded cap pin t start : 0<cap ->start+size t<=cap ->
 Forall (max_piece cap) (bundle pin (t,start)).
Proof.
 intros P B;unfold bundle,descriptors;constructor;
 [unfold max_piece;repeat constructor;cbn;lia|].
 rewrite Forall_map;apply Forall_forall;intros [u ps] H.
 apply pieces_bounded;[lia| |lia].
 exact (proj1(Forall_forall _ _) (hit_bounds (@roots_bounded t start cap B)) (u,ps) H).
Qed.
Lemma located_bundles cap pin ts :forall start,0<cap -> start+operands_size ts<=cap ->
 Forall (max_piece cap) (concat(map (bundle pin)(located start ts))).
Proof.
 induction ts as [|t ts IH];intros start P B;[constructor|].
 cbn [located map concat];apply Forall_app;split;[apply bundle_bounded|apply IH];
 unfold operands_size,total in B |- *;cbn [map fold_right] in B;lia.
Qed.
Lemma power_cover s : 2^Nat.log2_up(S s)<=2*(S s).
Proof.
 destruct s as [|s];[cbn;lia|].
 pose proof (Nat.log2_up_spec (S (S s)) ltac:(lia)) as [L H].
 destruct (Nat.log2_up (S (S s))) as [|k];[cbn;lia|].
 cbn [Nat.pred] in L;rewrite Nat.pow_succ_r';lia.
Qed.
Lemma catalog_limits ts : let s:=operands_size ts in let vs:=padded_atlas ts in
 length vs<=6*s /\ forall v,In v vs -> extent v<=6*s*(2*(s+1)).
Proof.
 intros s vs;pose proof (atlas_piece_budget ts) as B;change (total (@length SparseViewNames.piece) vs<=6*s) in B.
 assert (Nonempty:Forall (fun v:view=>0<length v) vs).
 { unfold vs,padded_atlas;rewrite Forall_map;apply Forall_forall;intros v _.
   unfold pad_view;rewrite length_app;cbn;lia. }
 assert (Count:forall vs:list view,Forall (fun v=>0<length v) vs ->length vs<=total (@length SparseViewNames.piece) vs).
 { induction 1;unfold total in *;cbn;lia. }
 split;[pose proof (Count vs Nonempty);lia|].
 assert (Widths:Forall (max_piece (2*(s+1))) vs).
 { unfold vs,padded_atlas;rewrite Forall_map;apply Forall_forall;intros v V.
   unfold pad_view,max_piece;apply Forall_app;split.
   - unfold atlas_views,bundles in V.
     apply (proj1(Forall_forall _ _) (@located_bundles (2*(s+1)) s ts 0 ltac:(lia) ltac:(unfold s;lia)) v V).
   - constructor;[|constructor];cbn [snd];pose proof (power_cover s) as C;
       unfold RadixCatalog.exponent;fold s;lia. }
 intros v V;apply (proj1 (Forall_forall _ _) Widths) in V as F.
 assert (L: length v<=total (@length SparseViewNames.piece) vs).
 { clear B Nonempty Widths. unfold total;induction vs;[contradiction|].
   destruct V as [<-|InV];cbn [map fold_right];[lia|specialize (IHvs InV);lia]. }
 assert (E:extent v<=length v*(2*(s+1))).
 { clear L V. induction F;unfold extent,widths in *;cbn [map fold_right length Nat.mul] in *;lia. }
 eapply Nat.le_trans;[exact E|];apply Nat.mul_le_mono_r;lia.
Qed.

Lemma seam_upper lengths : forall base p, In p (seams base lengths) ->
 p<=base+fold_right Nat.add 0 lengths.
Proof.
 induction lengths as [|l ls IH];intros b p M;[contradiction|].
 destruct ls as [|a ls];[contradiction|]. cbn [seams] in M;destruct M as [<-|M];
 cbn [fold_right];[lia|specialize(IH _ _ M);cbn [fold_right] in IH;lia].
Qed.
Definition coord_bound ts := 16*(S(operands_size ts))^2.
Lemma site_bounds ts w : 0<w -> forall x,In x (sites (catalog_bank ts) (padded_atlas ts) w) ->
 site_limit x<=coord_bound ts.
Proof.
 intros W x I;unfold sites in I;apply in_app_iff in I as [I|I].
 - apply in_map_iff in I as [a [<- I]];apply in_seq in I.
   unfold catalog_bank,catalog_text in I;rewrite length_map,length_app,flat_prefix_length in I.
   cbn [length marker Intervals.prefix site_limit] in *;unfold coord_bound;cbn [Nat.pow];nia.
 - apply in_flat_map in I as [id [Id I]];apply in_seq in Id;apply in_map_iff in I as [k [<- K]].
   pose proof (catalog_limits ts) as [Count E].
   assert (Mem:In (get_view (padded_atlas ts) id) (padded_atlas ts)) by (apply nth_In;lia).
   specialize (E _ Mem).
   apply (proj1 (@crossing_blocks_exact _ _ _ _ W)) in K as [p [M [L H]]].
   apply seam_upper in M. change (p<=extent (get_view (padded_atlas ts) id)) in M.
   assert (k<=k*w) by nia. cbn [site_limit];apply Nat.max_lub;unfold coord_bound;cbn [Nat.pow];nia.
Qed.

Lemma gathered_domain data pad vs j :
 Permutation (map fst (gathered_levels data pad vs j)) (sites data vs (2^j)).
Proof.
 rewrite gathered_levels_exact;destruct j;cbn [build_levels build Nat.pow];
 [rewrite map_map,map_id;apply Permutation_refl|apply level_domains].
Qed.
Definition old_catalog ts j := gathered_levels (catalog_bank ts) 0 (padded_atlas ts) j.
Definition child_requests ts j := level_requests (catalog_bank ts) (padded_atlas ts) (2^j).
Lemma data_length ts : length(catalog_bank ts)=S(operands_size ts).
Proof. unfold catalog_bank,catalog_text;rewrite length_map,length_app,flat_prefix_length;
 cbn [marker Intervals.prefix length];lia. Qed.

Lemma coordinate_ceiling ts j :
  Forall (fun s=>site_limit s<=2*coord_bound ts+1)
    (map fst (old_catalog ts j) ++ child_requests ts j).
Proof.
  apply Forall_app;split;apply Forall_forall;intros x I.
  - eapply Permutation_in in I;[|exact (@gathered_domain (catalog_bank ts) 0 (padded_atlas ts) j)].
    assert (W:0<2^j) by (pose proof (Nat.pow_nonzero 2 j ltac:(lia));lia).
    pose proof (@site_bounds ts (2^j) W x I);lia.
  - unfold child_requests,level_requests,destinations in I;apply in_flat_map in I as [s [M X]].
    assert (W:0<2*2^j) by (pose proof (Nat.pow_nonzero 2 j ltac:(lia));nia).
    pose proof (@site_bounds ts _ W s M) as B.
    assert (Data:length(catalog_bank ts)<=coord_bound ts) by (rewrite data_length;unfold coord_bound;cbn [Nat.pow];nia).
    assert (Resolve:forall d,site_limit(resolve (catalog_bank ts) (padded_atlas ts) (2^j) (child (2^j) s d))<=2*coord_bound ts+1).
    { intros [];destruct s as [p|id k];cbn [resolve child site_limit] in *.
      all:try solve [unfold canonical;pose proof (Nat.le_min_r (p+2^j) (length (catalog_bank ts)));
        pose proof (Nat.le_min_r (p+0) (length(catalog_bank ts)));lia].
      all:match goal with |- context[alias ?a ?b ?c ?d] => destruct (alias a b c d) as [src|] end;cbn [site_limit].
      all:try solve [unfold canonical;eapply Nat.le_trans with (m:=length(catalog_bank ts));[apply Nat.le_min_r|lia]].
      all:apply Nat.max_lub;lia. }
    cbn [In] in X;destruct X as [<-|[<-|[]]];apply Resolve.
Qed.

Lemma request_count data vs w : length(level_requests data vs w)=2*length(sites data vs (2*w)).
Proof. unfold level_requests,destinations;induction (sites data vs (2*w));cbn in *;lia. Qed.
Lemma queries_count f h qs : forall start,length(queries f h start qs)=length qs.
Proof. induction qs;intro i;cbn;auto. Qed.

Lemma gathered_values ts cap j : 2+7*operands_size ts<=cap ->
 Forall (fun a=>a<cap) (catalog_bank ts) ->
 Forall (fun p:site*nat=>snd p<cap) (old_catalog ts j).
Proof.
 intros B V;unfold old_catalog;rewrite gathered_levels_exact;destruct j as [|k].
 - exact (@level_names_below ts cap 0 B V).
 - cbn [build_levels];apply Forall_forall;intros [s n] I;cbn [snd].
   rewrite (@level_names _ _ _ _ I). eapply Nat.lt_le_trans.
   + apply RadixGroups.radix_pair_rank_bound,in_map. eapply Permutation_in;[apply level_domains|].
     exact (in_map (@fst site nat) _ _ I).
   + rewrite length_map;eapply Nat.le_trans;[exact (@atlas_level_budget ts (S k))|exact B].
Qed.
Lemma ceiling_width old qs cap : Forall (fun s=>site_limit s<=cap) (map fst old++qs) ->
 field old qs<=Nat.log2_up(S cap).
Proof.
 intro H;unfold field;apply Nat.log2_up_le_mono;apply le_n_S.
 induction H;cbn;lia.
Qed.
Lemma names_width old w : Forall (fun p :site*nat=>snd p<2^w) old -> value_width old<=w.
Proof. induction 1;unfold value_width in *;cbn [map fold_right];[lia|apply Nat.max_lub;[now apply numeral_bits|assumption]]. Qed.

(** The serialized stream has [q] words of [b*ceil(log2(q+2))] bits.
    Both children have their own return address even when every request
    reads the same cell. The scan's width includes the entire source
    packet and its write/request tag. *)
Theorem serialized_gather_widths ws lib b j :
  parse (records ws)=Some lib -> 0<b ->
  let q:=length ws in let ell:=NetBits.exponent q in let ts:=file_operands lib in
  Forall (fun x=>x<2^(b*ell)) ws ->
  let old:=old_catalog ts j in let qs:=child_requests ts j in
  let f:=field old qs in let h:=homes qs in
  f<=8*ell /\ h<=5*ell /\ packet_width f h old<=(b+23)*ell /\
  length(packets f h old qs)<=21*(q+1).
Proof.
 intros P B q ell ts Input old qs f h.
 assert (Rows:operands_size ts<=q).
 { pose proof (file_operand_budget lib) as T;pose proof (parse_storage _ _ P) as N.
   unfold records in N;rewrite length_map,length_seq in N.
   assert (length ws / 4 <= length ws) by (apply Nat.Div0.div_le_upper_bound;lia).
   unfold ts,q;lia. }
 assert (E:0<ell) by apply NetBits.exponent_pos. pose proof (NetBits.ex_bound q) as [_ Q];fold ell in Q.
 assert (F:f<=6+2*ell).
 { eapply Nat.le_trans;[apply ceiling_width,coordinate_ceiling|].
   apply Nat.log2_up_le_pow2;[lia|]. unfold coord_bound;cbn [Nat.pow].
   replace (6+2*ell) with (6+(ell+ell)) by lia;rewrite !Nat.pow_add_r;change (2^6) with 64;nia. }
 assert (Old:length old<=2+7*q).
 { pose proof (Permutation_length (@gathered_domain (catalog_bank ts) 0 (padded_atlas ts) j)) as L.
   rewrite length_map in L;unfold old,old_catalog;rewrite L;pose proof (atlas_level_budget ts j);lia. }
 assert (Req:length qs<=4+14*q).
 { unfold qs,child_requests;rewrite request_count. pose proof (@atlas_level_budget ts (S j)) as R.
   change (length(sites (catalog_bank ts) (padded_atlas ts) (2*2^j))<=2+7*operands_size ts) in R;lia. }
 assert (H:h<=4+ell).
 { unfold h,homes;apply Nat.log2_up_le_pow2;[lia|];rewrite Nat.pow_add_r;change (2^4) with 16;lia. }
 assert (V:value_width old<=field_bits b q).
 { apply names_width;apply gathered_values.
   - pose proof (field_capacity q B);lia.
   - pose proof (@catalog_labels_fit (records ws) lib (b*ell) P (payloads_fit ws _ Input)) as C.
     eapply Forall_impl;[|exact C]. intros x X;eapply Nat.lt_le_trans;[exact X|].
     unfold field_bits;fold ell;apply Nat.pow_le_mono_r;nia. }
 unfold field_bits in V;fold ell in V;unfold packet_width,aw;split;[lia|];split;[lia|];split;[nia|].
 unfold packets;rewrite length_app,length_rev,length_map,queries_count;lia.
Qed.

Definition lookup_charge old qs :=
  let f:=field old qs in let h:=homes qs in let kw:=S(aw f) in
  let width:=packet_width f h old in let rows:=length(packets f h old qs) in
  1+kw*(5*rows+3)+rows*(12*width+21)+2.

Corollary serialized_connected_lookup {A:Set} (o:term RadixPreparePorts.symbol A) ws lib b j :
 parse (records ws)=Some lib -> 0<b ->
 let q:=length ws in let ell:=NetBits.exponent q in let ts:=file_operands lib in
 Forall (fun x=>x<2^(b*ell)) ws ->
 let old:=old_catalog ts j in let qs:=child_requests ts j in
 connected_gather o old qs /\ lookup_charge old qs <= (3+18*108+21*(12*(b+23)+21))*(q+1)*ell.
Proof.
 intros P B q ell ts Input old qs;split;[apply connected_level_gather|].
 destruct (@serialized_gather_widths ws lib b j P B Input) as [F [H [W K]]].
 set (f:=field old qs) in *;set (h:=homes qs) in *;set (width:=packet_width f h old) in *.
 change (f<=8*ell) in F. change (width<=(b+23)*ell) in W.
 set (rows:=length(packets f h old qs));change (rows<=21*(q+1)) in K.
 unfold lookup_charge;fold f h width rows.
 assert (E:0<ell) by apply NetBits.exponent_pos.
 assert (T:S(aw f)<=18*ell) by (unfold aw;lia).
 eapply Nat.le_trans with (m:=1+(18*ell)*(5*(21*(q+1))+3)+(21*(q+1))*(12*((b+23)*ell)+21)+2).
 - repeat first [apply Nat.le_refl | exact T | exact W | exact K | apply Nat.add_le_mono | apply Nat.mul_le_mono].
 - replace ((3+18*108+21*(12*(b+23)+21))*(q+1)*ell) with
      ((q+1)*ell+(18*ell)*(108*(q+1))+(21*(q+1))*((12*(b+23)+21)*ell)+2*((q+1)*ell)) by ring.
   apply Nat.add_le_mono;[|nia]. apply Nat.add_le_mono;[|apply Nat.mul_le_mono_l;nia].
   apply Nat.add_le_mono;[nia|apply Nat.mul_le_mono_l;lia].
Qed.

(** The sum records exactly one connected child-gather trace for each
    transition from level [j] to [S j], in increasing order. *)
Inductive level_gather_paths {A:Set} (o:term RadixPreparePorts.symbol A) ts : nat -> nat -> Prop :=
| no_levels : level_gather_paths o ts 0 0
| next_level j prior t planes rounds work :
    level_gather_paths o ts j prior ->
    gather_trace o (old_catalog ts j) (child_requests ts j) t planes rounds work ->
    level_gather_paths o ts (S j) (prior+work).

Definition gather_factor b := 3+18*108+21*(12*(b+23)+21).
Definition catalog_kernel_factor b := 2*RadixWork.work_factor 7 14 (2*(b+4)) 1 1 + 2*gather_factor b.

(** Measured contractions of the child gathers, the half-pair sorts, and
    the archived-row sort on the same aligned file. Each graph path
    retains its own input and output ports. *)
Theorem serial_catalog_kernel_work {A:Set} (wire:A) ws lib b :
  aligned ws=true -> parse (records ws)=Some lib -> 0<b ->
  let q:=length ws in let ell:=NetBits.exponent q in let n:=Serial.bits b q in
  Forall (fun x=>x<2^(b*ell)) ws ->
  let ts:=file_operands lib in let key_width:=field_bits b q in
  exists d w e v g,
    RadixWork.batch_paths wire (2*key_width) (narrow_banks key_width ts) d w /\
    RadixWork.batch_paths wire (2*key_width) [as_bank (archived key_width ts)] e v /\
    level_gather_paths (var wire) ts (RadixCatalog.exponent ts) g /\
    w+v+g<=catalog_kernel_factor b*(n+1)*Nat.log2_up(n+2).
Proof.
  intros Aligned P B q ell n Fit ts key_width.
  destruct (@serial_catalog_sort_work ws lib b A wire Aligned P B Fit)
    as [_ [d [w [e [v [Narrow [Wide SortCost]]]]]]].
  assert (Stages:forall k,exists g,level_gather_paths (var wire) ts k g /\
     g<=k*(gather_factor b*(q+1)*ell)).
  { induction k as [|j IH];[exists 0;split;[apply no_levels|reflexivity]|].
    destruct IH as [prior [History Before]].
    destruct (@serialized_connected_lookup A (var wire) ws lib b j P B Fit)
      as [[t [planes [rounds [c Run]]]] Limit]. fold ts in Run,Limit.
    pose proof Run as Info;destruct Info as [_ [_ [_ [Actual _]]]].
    change (c<=lookup_charge (old_catalog ts j) (child_requests ts j)) in Actual.
    change (lookup_charge (old_catalog ts j) (child_requests ts j)<=gather_factor b*(q+1)*ell)
      in Limit. exists (prior+c);split;[eapply next_level;eassumption|rewrite Nat.mul_succ_l;lia]. }
  destruct (Stages (RadixCatalog.exponent ts)) as [g [Runs G]].
  exists d,w,e,v,g;split;[exact Narrow|];split;[exact Wide|];split;[exact Runs|].
  assert (Rows:operands_size ts<=q).
  { pose proof (file_operand_budget lib) as T;pose proof (parse_storage _ _ P) as N.
    unfold records in N;rewrite length_map,length_seq in N.
    assert (length ws / 4 <= length ws) by (apply Nat.Div0.div_le_upper_bound;lia).
    unfold ts,q;lia. }
  pose proof (@RadixWork.word_count_le_bits b q B) as Words;fold n in Words.
  assert (Levels:RadixCatalog.exponent ts<=Nat.log2_up(n+2)).
  { unfold RadixCatalog.exponent;apply Nat.log2_up_le_mono;lia. }
  pose proof (@RadixWork.serial_padding b q B) as Pad;fold ell n in Pad.
  assert (GatherCost:g<=2*gather_factor b*(n+1)*Nat.log2_up(n+2)).
  { eapply Nat.le_trans;[exact G|].
    replace (RadixCatalog.exponent ts*(gather_factor b*(q+1)*ell)) with
      ((gather_factor b*((q+1)*ell))*RadixCatalog.exponent ts) by ring.
    replace (2*gather_factor b*(n+1)) with (gather_factor b*(2*(n+1))) by ring.
    apply Nat.mul_le_mono;[apply Nat.mul_le_mono_l,Pad|exact Levels]. }
  fold q ell n in SortCost. unfold catalog_kernel_factor;rewrite !Nat.mul_add_distr_r.
  apply Nat.add_le_mono;assumption.
Qed.

Print Assumptions predecessor_padding.
Print Assumptions connected_level_gather.
Print Assumptions serialized_gather_widths.
Print Assumptions serialized_connected_lookup.
Print Assumptions serial_catalog_kernel_work.
