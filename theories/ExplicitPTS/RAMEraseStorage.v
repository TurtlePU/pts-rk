From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParallelFrame RAMParents
  RAMAncestors RAMScopeFields CompactRecords RecordRequests RecordContents RankLayout RAMEraseRegion RAMErasePacking RAMEraseWords
  Intervals PRAMClosed PRAMClassifier ClosedTarget CompactMachine CompactScope PRAMOperands PRAMDispatch RawIntervals OperandArena.
Import ListNotations.

(** The two boundaries and the prefix of packet lengths are computed once.
    Even a cast with no packet of its own addresses its erased source.
    The second word of a use is a virtual global leaf of width one. *)
Definition valid xs p:=match tag_at xs p with Some t=>if kind_eq (fst (layout t)) term then true else false|None=>false end.
Definition prefix_at xs:=offsets xs (cells_at xs).
Definition position xs p:=prefix_at xs (if valid xs p then first_slot xs p else capacity xs).
Definition extent xs p:=if valid xs p then prefix_at xs (last_slot xs p)-position xs p else 1.
Definition cell_data xs:=blocks xs (cells_at xs) 0 (capacity xs).
Definition padding xs:=2*capacity xs-length (cell_data xs).
Definition cells xs:=cell_data xs++(rank_token 0,0)::repeat (rank_token 0,0) (padding xs).
Definition width_packet xs i t:=match packet t with []=>[]|_::rest=>extent xs i::map (fun _=>1) rest end.
Definition widths xs:=blocks xs (width_packet xs) 0 (capacity xs)++1::repeat 1 (padding xs).
Definition value xs p:=if valid xs p then
  match recover (firstn (RAMFrameLanes.ends xs p-p) (skipn p xs)) with Some x=>shadow x|None=>rank 0 end
  else rank 0.

Lemma place_valid xs p x : RAMPlacement.placed xs p x->typeof x=term ->valid xs p=true.
Proof. intros X K; unfold valid;rewrite (known_tag _ _ _ X);unfold typeof in K;rewrite K;destruct (kind_eq term term);congruence. Qed.
Lemma shape_arity x:shape x->arities x.
Proof.
  induction x;cbn [shape arities];intros A;repeat match type of A with _ /\ _=>destruct A as [? A] end;
    match goal with H:snd (layout _) = _ |- _=>rewrite H end;cbn [length];intuition.
Qed.
Lemma place_value xs p x : shape x->RAMPlacement.placed xs p x->typeof x=term ->value xs p=shadow x.
Proof.
  intros A X K;unfold value;rewrite (place_valid _ _ _ X K),(located_end _ _ _ X).
  replace (p+nodes x-p) with (nodes x) by lia;destruct X as [tl X];rewrite X.
  change (emit p x tl) with (emit p x ([]++tl));rewrite emit_suffix,firstn_app,emitted_size;cbn [length].
  rewrite Nat.add_0_r,Nat.sub_diag;cbn [firstn];rewrite app_nil_r,firstn_all2 by (rewrite emitted_size;cbn;lia).
  rewrite (recover_complete _ x (shape_arity _ A)) by apply emitted_tags;reflexivity.
Qed.
Lemma width_extent xs i x : framed_region xs->shape x->RAMPlacement.placed xs i x->typeof x=term ->
  extent xs i=size (shadow x).
Proof.
  intros F A X K;unfold extent,position,prefix_at;rewrite (place_valid _ _ _ X K).
  unfold last_slot,first_slot;rewrite interval_length;[rewrite group_inside by (pose proof (located_size _ _ _ X);pose proof (nonempty_size x);lia);apply (subtree_count _ _ _ F A K X)|].
  pose proof (PRAMScan.covers (length xs)); unfold capacity,rounds;rewrite (located_end _ _ _ X);pose proof (located_size _ _ _ X);lia.
Qed.
Lemma address_x xs i : physical_tree xs -> valid xs i=true ->
  exists x,shape x /\ RAMPlacement.placed xs i x /\ typeof x=term.
Proof.
  intros [root [A [X N]]] V;unfold valid in V; destruct (tag_at xs i) as [t|] eqn:E;[|discriminate].
  destruct (kind_eq (fst (layout t)) term) as [K|];[|discriminate].
  assert (I:i<length xs) by (unfold tag_at in E;destruct (nth_error xs i) eqn:B;[apply nth_error_Some;congruence|discriminate]).
  destruct (all_nodes xs root 0 A X i ltac:(lia)) as [x [Y H]];exists x;rewrite (known_tag _ _ _ Y) in E;injection E as <-;auto.
Qed.
Lemma widths_agree xs i t : framed_region xs ->physical_tree xs ->tag_at xs i=Some t ->
  width_packet xs i t=widths_at xs i t.
Proof.
  intros F T E;unfold width_packet,widths_at.
  destruct (packet t) as [|u r] eqn:D;[reflexivity|].
  assert (K:fst (layout t)=term) by (destruct t;cbn [packet] in D;try discriminate;reflexivity).
  assert (V:valid xs i=true) by (unfold valid;rewrite E,K;destruct (kind_eq term term);congruence).
  destruct (address_x _ _ T V) as [x [S [X A]]];rewrite (width_extent _ _ _ F S X A),(subtree_count _ _ _ F S A X);reflexivity.
Qed.
Lemma aligns xs : forall p n,length (blocks xs (width_packet xs) p n)=length (blocks xs (cells_at xs) p n).
Proof.
  intros p n;unfold blocks;induction (seq p n) as [|i is IH];[reflexivity|];cbn [flat_map];rewrite !length_app,IH.
  unfold fetch;destruct (tag_at xs (origin xs i)) as [t|];[destruct t|];reflexivity.
Qed.
Lemma placed_interval xs p x : framed_region xs->physical_tree xs->shape x->typeof x=term->RAMPlacement.placed xs p x->
  exists pre post front back,
    position xs p=length pre /\ extent xs p=size (shadow x) /\length front=length pre /\
    cells xs=pre++annotated (current_h xs p) (shadow x)++post /\
    widths xs=front++sizes (shadow x)++back.
Proof.
  intros F T A K X; pose proof (width_extent _ _ _ F A X K) as Len.
  set (g:=group xs p);set (l:=first_slot xs p);set (r:=last_slot xs p);set (n:=capacity xs).
  assert (B:p<=RAMFrameLanes.ends xs p<=capacity xs).
  { rewrite (located_end _ _ _ X);pose proof (located_size _ _ _ X);pose proof (PRAMScan.covers (length xs));unfold capacity,rounds;lia. }
  exists (blocks xs (cells_at xs) 0 l),(blocks xs (cells_at xs) r (n-r)++(rank_token 0,0)::repeat (rank_token 0,0) (padding xs)),
    (blocks xs (width_packet xs) 0 l),(blocks xs (width_packet xs) r (n-r)++1::repeat 1 (padding xs)).
  split;[unfold position,prefix_at;rewrite (place_valid _ _ _ X K);apply offsets_length|].
  split;[exact Len|];split;[apply aligns|].
  assert (C:=blocks_parts xs (cells_at xs) g p (RAMFrameLanes.ends xs p) B).
  assert (W:=blocks_parts xs (width_packet xs) g p (RAMFrameLanes.ends xs p) B).
  change (boundary xs g p) with l in C,W;change (boundary xs g (RAMFrameLanes.ends xs p)) with r in C,W.
  fold n in C,W;rewrite (located_end _ _ _ X) in C,W;replace (p+nodes x-p) with (nodes x) in C,W by lia.
  assert (Q:region xs (width_packet xs) g p (nodes x)=region xs (widths_at xs) g p (nodes x)).
  { unfold region;apply flat_map_ext;intro i;destruct (RAMEraseRegion.owner xs i=?g);[|reflexivity].
    destruct (tag_at xs i) eqn:E;[apply widths_agree;auto|reflexivity]. }
  pose proof (located_size _ _ _ X);pose proof (nonempty_size x).
  rewrite Q in W;unfold g in C,W;rewrite (group_inside xs p ltac:(lia)) in C,W;
    rewrite (selected xs (cells_at xs) x p _ F A X (RAMEraseRegion.owner_le _ _)),Nat.eqb_refl in C;
    rewrite (selected xs (widths_at xs) x p _ F A X (RAMEraseRegion.owner_le _ _)),Nat.eqb_refl in W; cbn [gate] in C,W.
  rewrite (emitted_cells xs x p F A K X) in C;rewrite (emitted_widths xs x p F A K X) in W.
  unfold cells,widths,cell_data;fold n;rewrite C,W,!app_assoc;auto.
Qed.

Theorem erased_storage xs p : framed_region xs->physical_tree xs->
  resident (cells xs) (position xs p) (value xs p) /\extent xs p=size (value xs p).
Proof.
  intros F T;destruct (valid xs p) eqn:V.
  - destruct (address_x _ _ T V) as [x [A [X K]]];
    destruct (placed_interval _ _ _ F T A K X) as [pre [post [front [back [P [L [D [C W]]]]]]]].
    rewrite (place_value _ _ _ A X K);split;[|exact L].
    exists (current_h xs p);rewrite P,C;split;[rewrite !length_app,annotated_size;lia|].
    rewrite <- (annotated_size (shadow x) (current_h xs p));apply offset_slice.
  - unfold value,extent,position;rewrite V;split;[|reflexivity].
    exists 0;unfold prefix_at,cells,cell_data;rewrite offsets_length;cbn [size annotated];split.
    + rewrite length_app;cbn;lia.
    + unfold BlockNames.slice;rewrite skipn_app,skipn_all,Nat.sub_diag;reflexivity.
Qed.
Definition arena xs w high catalog:=arena_for xs (cells xs) (widths xs) (position xs) (extent xs) w high catalog.
Theorem full_arena xs w high catalog : framed_region xs->physical_tree xs->
  let d:=arena xs w high catalog in storage (rows d) (ptr d) (count d) (data_for xs (value xs)).
Proof. intros F T;apply full_storage;auto using erased_storage. Qed.
Lemma value_of_code xs p c : lexical_code c->RAMPlacement.placed xs p (proof_node c)->value xs p=erase c.
Proof.
  intros C X;destruct (proof_form c) as [K A];rewrite (place_value _ _ _ A X K);now apply shadow_code.
Qed.
Lemma scoped_lexical c:forall g h,scoped_code g h c=true->lexical_code c.
Proof.
  induction c;intros g h H; cbn [scoped_code] in H;repeat rewrite Bool.andb_true_iff in H;
    cbn [lexical_code];try destruct name;try discriminate;intuition eauto.
Qed.
Corollary array_proofs xs : reads_proofs xs (data_for xs (value xs)).
Proof. intros p c X [g [h H]];apply value_of_code;[exact (scoped_lexical c g h H)|exact X]. Qed.
Theorem erased_target xs w high catalog p c : framed_region xs->physical_tree xs->lexical_code c->
  RAMPlacement.placed xs p (proof_node c)->indexed_target (arena xs w high catalog) (erased_at p) (erase c).
Proof.
  intros F T C X;destruct (proof_form c) as [K A];
  destruct (placed_interval _ _ _ F T A K X) as [pre [post [front [back [P [B [D [R W]]]]]]]].
  rewrite (shadow_code c C) in R,W,B.
  exists (raw_cells xs++pre),post,(raw_sizes xs++front),back,(current_h xs p).
  unfold arena,arena_for;cbn [ptr count rows PRAMDispatch.ends pointer width_at].
  rewrite P,B;rewrite !length_app,OperandArena.prefix_size;
    split;[reflexivity|];split;[reflexivity|];split.
  - unfold raw_sizes;rewrite length_app,length_map,length_seq;cbn;lia.
  - rewrite R,W,!app_assoc;auto.
Qed.
