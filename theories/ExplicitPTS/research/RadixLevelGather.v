From Stdlib Require Import Arith.PeanoNat Lists.List Sorting.Permutation Sorting.Sorted Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetNumerals PRAMRadix PairSchedule
  GroupMachine RAMPortGraph RAMPortTrace.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixInteraction RadixOrder RadixPorts
  RadixWordScan RadixLookup RadixLevel SparseViewNames RadixGroups.
Import ListNotations.
Set Implicit Arguments.

Definition site_limit s := match s with Original i=>i | Window i k=>Nat.max i k end.
Definition field (old:table) (requests:list site) := Nat.log2_up
  (S(fold_right Nat.max 0 (map site_limit (map fst old ++ requests)))).
Definition bits f s := match s with
  | Original i => false::digits f i ++ digits f 0
  | Window i k => true::digits f i ++ digits f k end.
Definition aw f := S(f+f).
Lemma bits_length f s : length(bits f s)=aw f.
Proof. destruct s;cbn [bits length];rewrite length_app,!digits_length;reflexivity. Qed.
Lemma member_fits old reqs s : In s (map fst old ++ reqs) -> site_limit s<2^field old reqs.
Proof.
  intro H;pose proof (in_map site_limit _ _ H) as M.
  assert (F:forall xs x, In x xs -> x<=fold_right Nat.max 0 xs).
  { induction xs;intros x I;[contradiction|destruct I as [<-|I];cbn;[lia|specialize (IHxs _ I);lia]]. }
  specialize (F _ _ M);unfold field.
  set (q:=fold_right _ 0 _) in *;assert (S q<=2^Nat.log2_up(S q)) by (apply Nat.log2_up_le_pow2;lia);lia.
Qed.
Lemma bits_exact f x y : site_limit x<2^f -> site_limit y<2^f ->
 (number(bits f x)=number(bits f y) <-> x=y).
Proof.
  intros X Y;split;[|congruence]. intro E;apply binary_injective in E;[|now rewrite !bits_length].
  destruct x as [i|i k], y as [j|j l];cbn [site_limit bits] in *;try discriminate;
    injection E as E;apply split_equal in E as [L R];try now rewrite !digits_length.
  all:apply (f_equal number) in L,R;repeat rewrite digits_number in L by lia;
    repeat rewrite digits_number in R by lia;congruence.
Qed.

Definition write f (a:site*nat) := false :: bits f (fst a) ++ numeral (snd a).
Definition query f h home s := true :: bits f s ++ digits h home.
Fixpoint queries f h start (ss:list site) : list bytes :=
 match ss with []=>[] | s::tl=> query f h start s :: queries f h (S start) tl end.

(** Reversing the write bank makes the latest tied write exactly the first
    matching row of [read_name]. Every request has its own return slot. *)
Definition packets f h (old:table) ss := rev (map (write f) old) ++ queries f h 0 ss.
Definition source_name f (v:option bytes) :=
 match v with Some x=>number(skipn (S (aw f)) x) | None=>0 end.
Definition decode_reply f h (r:bytes) :=
 match skipn h r with true::x=>source_name f (Some x) | _=>0 end.
Lemma take_bits f s tail : firstn (aw f) (bits f s++tail)=bits f s.
Proof. rewrite <-(bits_length f s);apply OccurrenceViews.take_prefix. Qed.
Lemma drop_bits f s tail : skipn (aw f) (bits f s++tail)=tail.
Proof. rewrite <-(bits_length f s),skipn_app,skipn_all,Nat.sub_diag;reflexivity. Qed.
Lemma write_code f a : code (aw f) (write f a)=2*number(bits f (fst a)).
Proof. rewrite keyed;unfold address,ask,write;cbn [hd tl Nat.b2n];rewrite take_bits;lia. Qed.
Lemma write_name f a : source_name f (Some(write f a))=snd a.
Proof. unfold source_name,write;cbn [skipn];rewrite drop_bits;apply numeral_value. Qed.
Lemma query_address f h i s : address (aw f) (query f h i s)=number(bits f s).
Proof. unfold address,query;cbn [tl];now rewrite take_bits. Qed.
Lemma query_home f h i s : i<2^h -> home_number (aw f) h (query f h i s)=i.
Proof.
  intro I;unfold home_number,query;cbn [skipn];rewrite drop_bits,firstn_all2 by (rewrite digits_length;lia).
  apply digits_number,I.
Qed.
Lemma decoded_reply f h q v : decode_reply f h (reply (aw f) h q v)=source_name f v.
Proof. unfold decode_reply,reply;rewrite skipn_app,digits_length,Nat.sub_diag,skipn_all2 by (rewrite digits_length;lia).
 destruct v;reflexivity. Qed.
Lemma no_writes f h ss : forall i a,filter (fun x=>code (aw f) x =? 2*a) (queries f h i ss)=[].
Proof.
  induction ss as [|s ss IH];intros;[reflexivity|]. cbn [queries filter].
  destruct (code (aw f) (query f h i s) =? 2*a) eqn:E;[|apply IH].
  apply Nat.eqb_eq in E;rewrite keyed in E;cbn [ask query hd Nat.b2n] in E;lia.
Qed.
Lemma only_writes f old : filter ask (rev(map (write f) old))=[].
Proof. rewrite filter_rev;induction old;cbn [map filter ask write hd rev] in *;auto. Qed.
Lemma only_queries f h ss : forall i,filter ask (queries f h i ss)=queries f h i ss.
Proof. induction ss;intro i;cbn [queries filter ask query hd];[reflexivity|now rewrite IHss]. Qed.

Lemma asked_packets f h old ss : filter ask (packets f h old ss)=queries f h 0 ss.
Proof. unfold packets;rewrite filter_app,only_writes,only_queries;reflexivity. Qed.

Lemma latest_written f old : forall s, site_limit s<2^f ->
  Forall (fun a=>site_limit(fst a)<2^f) old ->
  source_name f (last_item (filter (fun x=>code (aw f) x =? 2*number(bits f s))
      (rev(map (write f) old)))) = read_name old s.
Proof.
  induction old as [|[t n] old IH];intros s S F;[reflexivity|].
  inversion F as [|? ? T Rest];subst.
  cbn [map rev read_name];rewrite filter_app;cbn [filter];rewrite write_code;cbn [fst] in T |- *.
  destruct (site_equal s t) as [->|N].
  - rewrite Nat.eqb_refl,last_snoc,write_name;reflexivity.
  - assert (B:number(bits f t)<>number(bits f s)) by
      (intro E;apply N;symmetry;exact (proj1 (@bits_exact f t s T S) E)).
    rewrite (proj2 (Nat.eqb_neq (2*number(bits f t)) (2*number(bits f s))) ltac:(lia)),app_nil_r;now apply IH.
Qed.

Lemma exact_query f h old ss i s :
  Forall (fun a=>site_limit(fst a)<2^f) old -> site_limit s<2^f ->
  source_name f (reference true (aw f) 0 (packets f h old ss) (query f h i s))=read_name old s.
Proof.
  intros T S;rewrite exact_read,query_address;unfold packets;rewrite filter_app,no_writes,app_nil_r.
  apply latest_written;assumption.
Qed.

Definition homes (ss:list site) := Nat.log2_up(S(length ss)).
Lemma home_space {A} (ss:list A) : length ss<2^Nat.log2_up(S(length ss)).
Proof. assert (S(length ss)<=2^Nat.log2_up(S(length ss))) by (apply Nat.log2_up_le_pow2;lia);lia. Qed.

Lemma answer_order f h old ss :
 let ps:=packets f h old ss in let rs:=answers true (aw f) 0 h ps ps in
 length ss<2^h -> map (value(home_key h)) rs=seq 0 (length ss).
Proof.
  intros ps rs Cap;unfold rs,answers;change (filter ask ps) with (filter ask (packets f h old ss));rewrite asked_packets.
  rewrite map_map. set (target:=fun q=>reference true (aw f) 0 ps q).
  assert (R:forall qs i, i+length qs<=2^h ->
    map (fun q=>value (home_key h) (reply (aw f) h q (target q))) (queries f h i qs)=seq i (length qs)).
  { induction qs;intros i C;cbn [queries length map seq];[reflexivity|].
    rewrite reply_home,query_home by (cbn [length] in C;lia);f_equal;apply IHqs;cbn [length] in C;lia. }
  apply R;lia.
Qed.

Lemma answers_names f h old ss :
  Forall (fun a=>site_limit(fst a)<2^f) old -> Forall (fun s=>site_limit s<2^f) ss ->
  let ps:=packets f h old ss in map (decode_reply f h) (answers true (aw f) 0 h ps ps)=map (read_name old) ss.
Proof.
  intros T Req ps;unfold answers;change (filter ask ps) with (filter ask (packets f h old ss));rewrite asked_packets.
  rewrite map_map. assert (R:forall qs i, Forall (fun s=>site_limit s<2^f) qs ->
    map (fun q=>decode_reply f h (reply (aw f) h q (reference true (aw f) 0 ps q))) (queries f h i qs)=map (read_name old) qs).
  { induction qs;intros i F;cbn [queries map];[reflexivity|]. inversion F;subst.
    rewrite decoded_reply;f_equal;[apply exact_query;assumption|now apply IHqs]. }
  now apply R.
Qed.

Lemma same_order {A} (k:A->nat) xs ys :
  NoDup(map k xs) -> map k xs=map k ys -> Permutation xs ys -> xs=ys.
Proof.
  revert ys;induction xs as [|a xs IH];intros [|b ys] D E P;try discriminate;[reflexivity|].
  inversion D as [|? ? Fresh Rest];subst.
  cbn [map] in E;injection E as Key Tail.
  assert (M:In b (a::xs)) by (eapply Permutation_in;[exact (Permutation_sym P)|now left]).
  destruct M as [M|M];[subst b|exfalso;apply Fresh;rewrite Key;now apply in_map].
  f_equal;apply IH;[exact Rest|exact Tail|now apply Permutation_cons_inv in P].
Qed.
Lemma ordered_seq n : forall start,StronglySorted Nat.le (seq start n).
Proof. induction n;intro;constructor;auto;apply Forall_forall;intros x H;apply in_seq in H;lia. Qed.

Lemma recovered f h old ss out : let ps:=packets f h old ss in
  let expected:=answers true (aw f) 0 h ps ps in length ss<2^h ->
  Permutation expected out -> StronglySorted Nat.le (map (value(home_key h)) out) ->
  out=expected.
Proof.
  intros ps expected H P O. set (key:=value(home_key h)).
  pose proof (@answer_order f h old ss H) as E;change (map key expected=seq 0 (length ss)) in E.
  symmetry. apply (@same_order _ key);[rewrite E;apply seq_NoDup| |exact P].
  apply GroupMachine.sorted_permutation;[rewrite E;apply ordered_seq|exact O|now apply Permutation_map].
Qed.

Definition returned f h ps :=
  let w:=aw f in let ys:=RadixOccurrenceGroups.cursor_sort (RadixLookup.key w) (S w) ps in
  let middle:=emitted true w 0 h ys (scan_words None(map emit ys)) in
  RadixOccurrenceGroups.cursor_sort (home_key h) h middle.

Lemma sorted_valued {A} (key:A->bytes) w xs :
  (forall a,length(key a)<=w) ->
  StronglySorted Nat.le (map (value key) (sorted_values key w xs)).
Proof. intro W;rewrite numeric_values;apply radix_sorted,Forall_forall;intros y M.
  apply in_map_iff in M as [a [<- _]];unfold value;eapply Nat.lt_le_trans;[apply word_range|].
  apply Nat.pow_le_mono_r;[lia|apply W].
Qed.

Lemma returned_exact f h old ss : length ss<2^h ->
  let ps:=packets f h old ss in returned f h ps=answers true (aw f) 0 h ps ps.
Proof.
  intros H ps;apply recovered;[exact H| |].
  - unfold returned;rewrite !RadixOccurrenceGroups.cursor_sort_exact;eapply Permutation_trans;[apply emitted_correct|apply sorted_permutation].
    + apply sorted_permutation.
    + unfold code;apply sorted_valued;intros;unfold RadixLookup.key;rewrite length_firstn;lia.
    + apply sorted_stable.
  - unfold returned;rewrite RadixOccurrenceGroups.cursor_sort_exact;apply sorted_valued;intros;unfold home_key;rewrite length_firstn;lia.
Qed.
Definition gather old ss :=
  let f:=field old ss in let h:=homes ss in
  map (decode_reply f h) (returned f h (packets f h old ss)).

Theorem batch_lookup_exact old ss : gather old ss=map (read_name old) ss.
Proof.
  unfold gather;rewrite returned_exact by apply home_space;apply answers_names;apply Forall_forall;intros x I.
  - apply member_fits,in_or_app;left;now apply in_map.
  - apply member_fits,in_or_app;auto.
Qed.

Definition destinations data vs w ss :=
  flat_map (fun s => [resolve data vs w (child w s false); resolve data vs w (child w s true)]) ss.

Fixpoint attach_children (ss:list site) (names:list nat) : list row :=
  match ss,names with
  | s::rest,l::r::tail => (s,(l,r))::attach_children rest tail
  | _,_ => [] end.
Lemma attach_exact data vs w old ss :
  attach_children ss (gather old (destinations data vs w ss)) =
    input_rows ss (successors data vs w old).
Proof.
  rewrite batch_lookup_exact. unfold destinations,input_rows.
  induction ss as [|s ss IH];[reflexivity|]. cbn [flat_map map List.app attach_children].
  f_equal;exact IH.
Qed.
Definition label_attached (rows:list row) :=
  let f:=field_width (map snd rows) in let key:=key_field f in
  map strip (label_rows (value key) (sorted_values key (2*f) rows) 0).

Definition step data vs w old ss :=
  label_attached (attach_children ss (gather old (destinations data vs w ss))).
Theorem gathered_level_exact data vs w old ss :
  step data vs w old ss=label_level ss (successors data vs w old).
Proof. unfold step;rewrite attach_exact;reflexivity. Qed.

Fixpoint gathered_levels data pad vs j : table :=
  match j with
  | 0=>build data pad vs radix_pair_rank 0
  | S k=>let w:=2^k in step data vs w (gathered_levels data pad vs k) (sites data vs (2*w)) end.
Theorem gathered_levels_exact data pad vs j :
  gathered_levels data pad vs j=build_levels data pad vs j.
Proof. induction j;[reflexivity|]. cbn [gathered_levels build_levels];rewrite IHj;apply gathered_level_exact. Qed.
Corollary gathered_reads data pad vs j s :
  read_name (gathered_levels data pad vs j) s=read_name (build data pad vs radix_pair_rank j) s.
Proof. rewrite gathered_levels_exact;apply batched_names_exact. Qed.

(** The scan carries whole source records; the extra tag plane records
    presence. The second sort uses the readback of that scan. *)
Definition max_payload (ps:list bytes) := fold_right Nat.max 0 (map (@length bool) ps).
Definition gather_paths {A:Set} (wire:A) f h ps out :=
  let w:=aw f in
  exists sorted d cost rd rc,
    RAMPortTrace.path RadixPorts.positive RadixPorts.table
      (diagram (Loop (S w) (RadixLookup.initial w ps)) (var wire)) d cost (diagram (Answer sorted)(var wire)) /\
    d<=1+S w*(3*(Nat.log2_up(S(length ps))+S w)+4) /\ cost<=1+S w*(5*length ps+3) /\
    scan_result w (max_payload ps) ps sorted /\
    let ys:=map (@snd bytes bytes) (opt_contents sorted) in
    let middle:=emitted true w 0 h ys (scan_words None(map emit ys)) in
    let rows:=RadixOccurrenceGroups.pack_rows (Nat.log2_up(S(length middle)))
       (map (RadixOrder.pending (home_key h) 0) middle) in
    RAMPortTrace.path RadixPorts.positive RadixPorts.table
       (diagram (Loop h rows) (var wire)) rd rc (diagram (Answer out)(var wire)) /\
    rd<=1+h*(3*(Nat.log2_up(S(length middle))+h)+4) /\ rc<=1+h*(5*length middle+3).

Theorem physical_gather old ss (A:Set) (i:A) : let f:=field old ss in let h:=homes ss in
  exists out,gather_paths i f h (packets f h old ss) out /\
   map (decode_reply f h) (map (@snd bytes bytes) (opt_contents out))=gather old ss.
Proof.
  intros f h;set (ps:=packets f h old ss).
  destruct (@batch_ports true (aw f) 0 h (max_payload ps) ps A i) as
    [sorted [d [v [Go [D [V [Scan [out [rd [rc [End [RD [RC [Perm O]]]]]]]]]]]]]].
  exists out;split.
  - exists sorted,d,v,rd,rc;repeat split;assumption.
  - assert (H:length ss<2^h) by apply home_space.
    rewrite (@recovered f h old ss _ H Perm O);unfold gather;fold f h;
    now rewrite returned_exact by exact H.
Qed.
Corollary physical_level data vs w old ss (A:Set) (i:A) :
 let qs:=destinations data vs w ss in let f:=field old qs in let h:=homes qs in
 exists out,gather_paths i f h (packets f h old qs) out /\
   label_attached (attach_children ss
     (map (decode_reply f h) (map (@snd bytes bytes) (opt_contents out)))) =
   label_level ss (successors data vs w old).
Proof.
  intros qs f h;destruct (@physical_gather old qs A i) as [out [P E]];exists out;split;[exact P|].
  fold f h in E;rewrite E;change (step data vs w old ss=label_level ss (successors data vs w old));apply gathered_level_exact.
Qed.

Print Assumptions batch_lookup_exact.
Print Assumptions gathered_levels_exact.
Print Assumptions gathered_reads.
Print Assumptions physical_level.
