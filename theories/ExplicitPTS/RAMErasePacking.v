From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParallelFrame RAMParents RAMAncestors RAMFileLayout RAMScopeFields
  CompactRecords RecordRequests RankLayout RAMEraseRegion Intervals PRAMClosed PRAMClassifier PRAMScan SortingNetwork
  Routing GroupedRanges.
Import ListNotations.

Definition rounds (xs:list record):=scan_depth (length xs).
Definition capacity xs:=2^rounds xs.
Definition group xs i:=if i <? length xs then RAMEraseRegion.owner xs i else i.
Lemma group_inside xs i:i<length xs->group xs i=RAMEraseRegion.owner xs i.
Proof. unfold group;intro I;now rewrite (proj2 (Nat.ltb_lt _ _) I). Qed.
Definition origin xs:=read (order (rounds xs) (group xs)).
Definition boundary xs gp p:=bound (rounds xs) (group xs) (gp*capacity xs+p).
Definition first_slot xs p:=boundary xs (group xs p) p.
Definition last_slot xs p:=boundary xs (group xs p) (RAMFrameLanes.ends xs p).
Definition fetch {A} xs (pack:nat->tag->list A) p:=match tag_at xs p with Some t=>pack p t | None=>[] end.
Definition blocks {A} xs (pack:nat->tag->list A) at_ len:=flat_map (fun j=>fetch xs pack (origin xs j)) (seq at_ len).
Definition offsets {A} xs (pack:nat->tag->list A) :=PRAMScan.prefix (fun j=>length (fetch xs pack (origin xs j))).
Lemma boundary_order xs g lo hi:lo<=hi ->boundary xs g lo<=boundary xs g hi<=capacity xs.
Proof.
  intro L;pose proof (bound_spec (rounds xs) (group xs) (g*capacity xs+lo)) as [B [A C]].
  pose proof (bound_spec (rounds xs) (group xs) (g*capacity xs+hi)) as [K [D E]].
  fold (capacity xs) in *;fold (boundary xs g lo) in *;fold (boundary xs g hi) in *.
  split;[|lia];destruct (Nat.lt_ge_cases (boundary xs g hi) (boundary xs g lo));[|lia].
  specialize (A _ H);specialize (E (boundary xs g hi) ltac:(lia));lia.
Qed.
Lemma blocks_app {A} xs (pack:nat->tag->list A) p a b :
  blocks xs pack p (a+b)=blocks xs pack p a++blocks xs pack (p+a) b.
Proof. unfold blocks;now rewrite seq_app,flat_map_app. Qed.
Lemma offsets_length {A} xs (pack:nat->tag->list A) i:
  offsets xs pack i=length (blocks xs pack 0 i).
Proof.
  induction i;[reflexivity|];replace (S i) with (i+1) at 2 by lia;rewrite blocks_app,length_app,Nat.add_0_l;
  cbn [offsets PRAMScan.prefix];fold (offsets xs pack i);rewrite IHi;f_equal;change (length (fetch xs pack (origin xs i))=length (fetch xs pack (origin xs i)++[]));now rewrite app_nil_r.
Qed.
Lemma flatten_map {A B C} (f:B->list C) (g:A->B) xs :flat_map (fun x=>f (g x)) xs=flat_map f (map g xs).
Proof. induction xs;cbn;congruence. Qed.
Lemma blocks_middle {A} xs (pack:nat->tag->list A) g lo hi : lo<=hi<=capacity xs ->
  blocks xs pack (boundary xs g lo) (boundary xs g hi-boundary xs g lo)=RAMEraseRegion.region xs pack g lo (hi-lo).
Proof.
  intro B;unfold blocks;rewrite flatten_map; change (flat_map (fetch xs pack)
    (addresses (rounds xs) (group xs) g lo hi)=RAMEraseRegion.region xs pack g lo (hi-lo));rewrite grouped_range by exact B.
  unfold RAMEraseRegion.region; induction (seq lo (hi-lo)) as [|p ps IH];[reflexivity|].
  cbn [filter flat_map];unfold group at 1;destruct (Nat.ltb_spec0 p (length xs)) as [P|P].
  - destruct (RAMEraseRegion.owner xs p=?g);cbn [flat_map];now rewrite ?IH.
  - assert (E:tag_at xs p=None) by (unfold tag_at;rewrite (proj2 (nth_error_None xs p) ltac:(lia));reflexivity).
    destruct (p=?g),(RAMEraseRegion.owner xs p=?g);cbn [flat_map];unfold fetch at 1 || idtac;rewrite ?E;cbn [List.app];now rewrite ?IH.
Qed.
Lemma blocks_parts {A} xs (pack:nat->tag->list A) g lo hi:lo<=hi<=capacity xs ->
  let l:=boundary xs g lo in let r:=boundary xs g hi in
  blocks xs pack 0 (capacity xs)=blocks xs pack 0 l++RAMEraseRegion.region xs pack g lo (hi-lo)++
    blocks xs pack r (capacity xs-r).
Proof.
  intros B l r;pose proof (boundary_order xs g lo hi ltac:(lia)) as K;fold l r in K.
  rewrite <-blocks_middle by assumption;fold l r.
  replace (capacity xs) with (l+((r-l)+(capacity xs-r))) at 1 by lia;
  rewrite blocks_app,Nat.add_0_l,blocks_app;replace (l+(r-l)) with r by lia;reflexivity.
Qed.
Lemma interval_length {A} xs (pack:nat->tag->list A) g lo hi:lo<=hi<=capacity xs ->
  offsets xs pack (boundary xs g hi)-offsets xs pack (boundary xs g lo)=length (RAMEraseRegion.region xs pack g lo (hi-lo)).
Proof.
  intro B;rewrite !offsets_length;pose proof (boundary_order xs g lo hi ltac:(lia)) as K.
  set (l:=boundary xs g lo);set (r:=boundary xs g hi);fold l r in K.
  replace r with (l+(r-l)) at 1 by lia;rewrite blocks_app,length_app,Nat.add_0_l;
  pose proof (blocks_middle xs pack g lo hi B) as E;fold l r in E;rewrite E;lia.
Qed.
