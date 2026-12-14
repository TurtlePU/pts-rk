From Stdlib Require Import Arith.PeanoNat Arith.Compare_dec List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMParents RAMScopeFields RAMAncestors
  ClosedTarget CompactMachine CompactScope CompactRecords RecordRequests RecordContents FileDecision
  Intervals RankLayout PRAMClosed PRAMClassifier PRAMOperands.
Import ListNotations.

(** Raw terms already occupy consecutive record positions. All positions
    are retained in this bank so that no prefix sum is needed. A last cell
    contains the default used by out-of-kind and out-of-range operands. *)
Definition raw_token t:=match t with rSort r=>rank_token r|rVar k=>index_token k|rGlobal j=>global_token j
  |rPi=>binary_token prod_tag|rLam=>binary_token lam_tag|rApp=>binary_token app_tag|_=>rank_token 0 end.
Definition cell xs i:=match tag_at xs i with Some t=>(raw_token t,current_h xs i)|None=>(rank_token 0,0) end.
Definition raw_cells xs:=map (cell xs) (seq 0 (length xs))++[(rank_token 0,0)].
Definition span_at xs p:=ends xs p-p.
Definition raw_sizes xs:=map (span_at xs) (seq 0 (length xs))++[1].
Definition raw_address xs p:=match tag_at xs p with Some t=>if kind_eq (fst (layout t)) Framing.raw then p else length xs|None=>length xs end.
Definition raw_count xs p:=if raw_address xs p=?length xs then 1 else span_at xs p.
Definition segment {A} (f:nat->A) p n:=map f (seq p n).
Lemma append_segment {A} (f:nat->A) p u v:segment f p (u+v)=segment f p u++segment f (p+u) v.
Proof. unfold segment;now rewrite seq_app,map_app. Qed.
Lemma full_segment {A} (f:nat->A) n p len tail : p+len<=n ->
  segment f 0 n++tail=segment f 0 p++segment f p len++(segment f (p+len) (n-p-len)++tail).
Proof.
  intro B;replace n with (p+(len+(n-p-len))) at 1 by lia;rewrite !append_segment,Nat.add_0_l;now rewrite !app_assoc.
Qed.
Lemma node_cell xs p x : placed xs p x ->cell xs p=(raw_token (top x),current_h xs p).
Proof. intro X;unfold cell;now rewrite (known_tag _ _ _ X). Qed.
Lemma raw_children_depth xs p o t u : framed_region xs ->placed xs p (raw_node (ClosedTarget.node o t u)) ->
  current_h xs (S p)=current_h xs p /\ current_h xs (S p+size t)=under o (current_h xs p).
Proof.
  intros F X;pose proof (field_levels xs p _ 0 F (proj2 (raw_form _)) X 0 ltac:(destruct o;cbn;lia)) as [_ A].
  pose proof (field_levels xs p _ 0 F (proj2 (raw_form _)) X 1 ltac:(destruct o;cbn;lia)) as [_ B].
  destruct o;unfold position,next_h in A,B;cbn [raw_node children_of starts nth increment top Nat.b2n Nat.eqb] in A,B;
    rewrite raw_length in B;cbn [under];lia.
Qed.
Theorem raw_placement xs : framed_region xs ->forall t p,placed xs p (raw_node t) ->
  segment (cell xs) p (size t)=annotated (current_h xs p) t /\ segment (span_at xs) p (size t)=sizes t.
Proof.
  intro F;induction t;intros p X;pose proof (node_cell _ _ _ X) as C;pose proof (located_end _ _ _ X) as V;rewrite raw_length in V.
  all: try solve [cbn [size segment seq map annotated sizes];rewrite C;unfold span_at;rewrite V;cbn [size];replace (p+1-p) with 1 by lia;split;reflexivity].
  pose proof (children_placed _ _ _ X) as [A [B _]];rewrite raw_length in B.
  destruct (raw_children_depth _ _ _ _ _ F X) as [L R];specialize (IHt1 _ A) as [W N];specialize (IHt2 _ B) as [Y M].
  change ((cell xs p::segment (cell xs) (S p) (size t1+size t2))=_ /\ (span_at xs p::segment (span_at xs) (S p) (size t1+size t2))=_) ||
     idtac.
  cbn [size annotated sizes];change (segment (cell xs) p (S (size t1+size t2))) with (cell xs p::segment (cell xs) (S p) (size t1+size t2));
    change (segment (span_at xs) p (S (size t1+size t2))) with (span_at xs p::segment (span_at xs) (S p) (size t1+size t2)).
  rewrite !append_segment,C,W,Y,N,M,L,R;unfold span_at;rewrite V;destruct o;cbn [top raw_node raw_token size];split;f_equal;lia.
Qed.
Definition covers xs x:=forall p,shape x ->placed xs p x ->forall i,p<=i<p+nodes x ->
  exists y,placed xs i y /\ shape y.
Lemma fields_cover xs ts : Forall (covers xs) ts -> Forall shape ts ->
  forall s,situated xs s ts -> forall i,s<=i<s+extent ts -> exists y,placed xs i y /\ shape y.
Proof.
  intro H;induction H as [|x ts H T IH];intros S s X i B;cbn [extent] in B;[lia|].
  inversion S as [|? ? SX SS];subst;destruct X as [X Y];destruct (lt_dec i (s+nodes x)).
  - apply (H s SX X);lia.
  - apply (IH SS (s+nodes x) Y);lia.
Qed.
Lemma all_nodes xs x : covers xs x.
Proof.
  induction x;intros p S X i B;destruct (Nat.eq_dec p i) as [->|K];try solve [eexists;split;eassumption].
  all: match type of X with placed _ _ ?y =>
    assert (F:Forall (covers xs) (children_of y)) by (cbn [children_of];repeat (first [assumption|constructor]));
    apply (fields_cover xs _ F (proj2 (fields_shape _ S)) (Datatypes.S p) (children_placed _ _ _ X));
    rewrite fields_extent in B;lia end.
Qed.
Lemma raw_inverse x : shape x ->typeof x=Framing.raw ->exists t,x=raw_node t.
Proof.
  induction x;intros S K;unfold typeof in K;destruct t;cbn [shape top layout fst snd] in K,S;try discriminate;
    repeat match goal with H:_ /\ _ |- _=>destruct H end;try discriminate.
  all: try (eexists (ClosedTarget.rank _);reflexivity);try (eexists (ClosedTarget.index _);reflexivity);try (eexists (symbol _);reflexivity).
  all: match goal with H:[_;_]=[_;_] |- _=>injection H as A B;destruct (IHx1 ltac:(assumption) ltac:(symmetry;exact A)) as [u ->];
    destruct (IHx2 ltac:(assumption) ltac:(symmetry;exact B)) as [v ->] end.
  all: first [exists (ClosedTarget.node prod_tag u v);reflexivity|exists (ClosedTarget.node lam_tag u v);reflexivity|exists (ClosedTarget.node app_tag u v);reflexivity].
Qed.
Definition physical_tree xs:=exists x,shape x /\ placed xs 0 x /\ nodes x=length xs.
Lemma origin_file xs f : CompactRecords.represents xs f ->physical_tree xs.
Proof. intro X;apply file_offsets in X;exists (library_node f);split;[apply (proj2 (file_form f))|];rewrite X;split;[now exists []|rewrite emitted_size;cbn;lia]. Qed.
Lemma raw_address_cases xs p : physical_tree xs ->
  (exists t,placed xs p (raw_node t) /\ raw_address xs p=p) \/ raw_address xs p=length xs.
Proof.
  intros [x [S [X N]]];unfold raw_address;destruct (tag_at xs p) as [t|] eqn:C;[|now right].
  destruct (kind_eq (fst (layout t)) Framing.raw);[|now right].
  assert (I:p<length xs) by (unfold tag_at in C;destruct (nth_error xs p) eqn:E;[apply nth_error_Some;congruence|discriminate]).
  destruct (all_nodes xs x 0 S X p ltac:(lia)) as [y [Y SY]];rewrite (known_tag _ _ _ Y) in C;injection C as C;subst t.
  destruct (raw_inverse y SY e) as [v ->];left;exists v;auto.
Qed.
Definition read_raw xs p:=if raw_address xs p=?length xs then rank 0 else ordinary (contents_at xs) p.
Lemma read_raw_valid xs p t : placed xs p (raw_node t) ->read_raw xs p=t.
Proof.
  intro X;unfold read_raw,raw_address;rewrite (known_tag _ _ _ X);destruct (kind_eq _ _) as [K|K];
    [|exfalso;apply K;apply (proj1 (raw_form t))];pose proof (located_size _ _ _ X);pose proof (nonempty_size (raw_node t));
    rewrite (proj2 (Nat.eqb_neq p (length xs)) ltac:(lia));apply (proj1 (contents_laws xs));assumption.
Qed.
Theorem raw_storage xs p : framed_region xs ->physical_tree xs ->
  resident (raw_cells xs) (raw_address xs p) (read_raw xs p) /\ raw_count xs p=size (read_raw xs p).
Proof.
  intros F T;destruct (raw_address_cases _ p T) as [[v [X Addr]]|Def].
  - rewrite (read_raw_valid _ _ _ X),Addr;pose proof (located_size _ _ _ X) as B;rewrite raw_length in B;pose proof (MarkedCursor.tree_positive v).
    split;[|unfold raw_count,span_at;rewrite Addr,(proj2 (Nat.eqb_neq p (length xs)) ltac:(lia)),(located_end _ _ _ X),raw_length;lia].
    exists (current_h xs p);unfold raw_cells;split;[rewrite length_app,length_map,length_seq;lia|].
    change (BlockNames.slice (segment (cell xs) 0 (length xs)++[(rank_token 0,0)]) p (size v)=annotated (current_h xs p) v).
    rewrite (full_segment _ _ _ _ _ B),(proj1 (raw_placement _ F _ _ X)).
    pose proof (offset_slice (segment (cell xs) 0 p) (annotated (current_h xs p) v)
      (segment (cell xs) (p+size v) (length xs-p-size v)++[(rank_token 0,0)])) as Slice.
    unfold segment in *;rewrite length_map,length_seq,annotated_size in Slice;exact Slice.
  - unfold read_raw,raw_count;rewrite Def,Nat.eqb_refl;split;[|reflexivity].
    exists 0;cbn [size annotated];split;unfold raw_cells;[rewrite length_app,length_map,length_seq;cbn;lia|].
    unfold BlockNames.slice;rewrite skipn_app,skipn_all2 by (rewrite length_map,length_seq;lia);
       rewrite length_map,length_seq,Nat.sub_diag;reflexivity.
Qed.
