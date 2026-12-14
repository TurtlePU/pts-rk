From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordRequests RAMFrameLanes RAMScopeFields RAMEraseWords RAMErasePacking RAMEraseStorage
  RAMEraseScan PRAMScan PRAMProgram PRAMState PRAMRows PRAMNames GroupedRanges GroupMachine RadixMachine RangeMachine.
Import ListNotations.

(** Dense lanes locate their packet with a binary search in the inclusive
    packet lengths. An empty packet is skipped, including runs of casts.
    The extra lane and any padding select the caller's sentinel word. *)
Definition dense_slot xs j:=lower (S (rounds xs)) (scanned xs) (S j) 0 (capacity xs).
Lemma dense_cut xs j: let q:=dense_slot xs j in cut (capacity xs) (scanned xs) (S j) q q.
Proof.
  apply locate;[intros i k B K;apply prefix_mono;lia|unfold cut;intuition lia|].
  unfold capacity;rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 (rounds xs));lia.
Qed.
Lemma contains_dense xs j : j<starts xs (capacity xs) ->
  let q:=dense_slot xs j in q<capacity xs /\ starts xs q<=j<starts xs (S q).
Proof.
  intros J q;pose proof (dense_cut xs j) as [B [L R]];fold q in B,L,R.
  assert (K:q<capacity xs).
  { destruct (Nat.eq_dec q (capacity xs)) as [E|];[|lia].
    unfold capacity in E,J;destruct (2^rounds xs) as [|k];[unfold starts in J;cbn in J;lia|].
    specialize (L k ltac:(lia));unfold scanned in L;lia. }
  split;[exact K|];split;[destruct q as [|k];[unfold starts;cbn;lia|specialize (L k ltac:(lia));unfold scanned in L;lia]
      |specialize (R q ltac:(lia));unfold scanned in R;lia].
Qed.
Definition gather_slot xs qn src dst:=Command qn src src dst
  (Assign KeyReg (plusE Lane (Const 1)) (Assign LowReg (Const 0) (Assign HighReg (Const (capacity xs)) (search (S (rounds xs)))))).
Lemma gather_slots xs qn src dst m:agrees (capacity xs) (m src) (scanned xs) ->
  let c:=gather_slot xs qn src dst in agrees qn (transition c m dst) (dense_slot xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=50*qn*(rounds xs+2) /\stage_span (as_stage c m)<=50*(rounds xs+2).
Proof.
  intros A c;assert (V:forall i,execute (incoming m c) i initialized (lane_program c)=(i,dense_slot xs i)).
  { intros i;cbn [c gather_slot lane_program execute eval plusE calculate];rewrite search_value;
    cbn [setreg incoming c gather_slot left_port right_port banks];rewrite Nat.add_1_r.
    unfold dense_slot;f_equal;apply lower_agrees with (n:=capacity xs);auto;lia. }
  destruct (command_lane c m ltac:(intros;rewrite V;reflexivity)) as [L D].
  split;[intros i I;change (transition c m (destination c) i=dense_slot xs i);rewrite (D i I),V;reflexivity|].
  split;[exact L|];pose proof (search_cost (S (rounds xs))).
  destruct (uniform_blocks c m (50*(rounds xs+2)) ltac:(cbn [c gather_slot lane_program budget expression_bound plusE];lia)).
  cbn [c gather_slot width] in *;nia.
Qed.
Definition slots_match {A} xs (pack:nat->tag->list A):=forall i,
  length (fetch xs pack (origin xs i))=packet_width xs i.
Lemma length_to {A} xs (pack:nat->tag->list A) : slots_match xs pack ->forall q,
  length (blocks xs pack 0 q)=starts xs q.
Proof. intros M q;rewrite <-offsets_length;apply prefix_agrees;intros;apply M. Qed.
Lemma slot_word_correct {A} xs (pack:nat->tag->list A) (d:A) j:slots_match xs pack ->
  let q:=dense_slot xs j in let off:=starts xs q in
  nth j (blocks xs pack 0 (capacity xs)++[d]) d=
   if j <? starts xs (capacity xs) then nth (j-off) (fetch xs pack (origin xs q)) d else d.
Proof.
  intros M q off;destruct (Nat.ltb_spec0 j (starts xs (capacity xs))) as [J|J].
  - destruct (contains_dense xs j J) as [Q [L U]];fold q in L,U,Q;fold off in L.
    rewrite app_nth1 by (rewrite length_to by assumption;assumption).
    replace (capacity xs) with (q+(capacity xs-q)) at 1 by lia;rewrite blocks_app,Nat.add_0_l,app_nth2 by
      (rewrite length_to by assumption;auto).
    rewrite length_to by assumption;fold off.
    replace (capacity xs-q) with (1+(capacity xs-S q)) by lia;rewrite blocks_app,Nat.add_1_r.
    change (blocks xs pack q 1) with (fetch xs pack (origin xs q)++[]).
    rewrite app_nil_r,app_nth1;[reflexivity|];rewrite M.
    change (j<starts xs q+packet_width xs q) in U;unfold off;lia.
  - rewrite app_nth2 by (rewrite length_to by assumption;lia).
    destruct (j-length (blocks xs pack 0 (capacity xs)));reflexivity || (destruct n;reflexivity).
Qed.
Lemma empty_suffix xs j : starts xs (capacity xs)<=j ->dense_slot xs j=capacity xs.
Proof.
  intros J;pose proof (dense_cut xs j) as [B [L R]];set (q:=dense_slot xs j) in *.
  destruct (Nat.lt_ge_cases q (capacity xs));[|lia];specialize (R q ltac:(lia)).
  pose proof (prefix_mono (packet_width xs) (S q) (capacity xs) ltac:(lia));unfold scanned,starts in *;lia.
Qed.
Lemma small_width xs q:packet_width xs q<=2.
Proof. unfold packet_width,fetch;destruct (tag_at xs (origin xs q)) as [t|];[destruct t|];cbn;lia. Qed.
Lemma offset_bit xs j : j<starts xs (capacity xs) -> j-starts xs (dense_slot xs j)<2.
Proof.
  intros J;destruct (contains_dense xs j J) as [_ [L U]];set (q:=dense_slot xs j) in *.
  change (j<starts xs q+packet_width xs q) in U;pose proof (small_width xs q);lia.
Qed.
Definition address xs j:=let q:=dense_slot xs j in
  if q <? capacity xs then 2*q+(j-starts xs q) else 2*capacity xs.
Definition addr_cmd xs qn qp pp dst:=let q:=ReadAt LeftBank Lane in Command qn qp pp dst
  (Publish Lane (Select (ltE q (Const (capacity xs)))
    (plusE (Calc Times (Const 2) q) (minusE Lane (beforeE q))) (Const (2*capacity xs)))).
Lemma addr_effect xs qn qp pp dst m :agrees qn (m qp) (dense_slot xs) ->
  agrees (capacity xs) (m pp) (scanned xs) ->
  let c:=addr_cmd xs qn qp pp dst in agrees qn (transition c m dst) (address xs) /\
  legal_stage (as_stage c m) /\stage_work (as_stage c m)<=30*qn /\stage_span (as_stage c m)<=30.
Proof.
  intros Q P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros i I;change (transition c m (destination c) i=address xs i);rewrite (D i I).
    cbn [c addr_cmd lane_program execute snd eval ltE minusE plusE calculate].
    rewrite before_value with (v:=m qp i) by reflexivity.
    cbn [c addr_cmd incoming left_port right_port banks];rewrite Q by assumption.
    unfold address;set (q:=dense_slot xs i);destruct (Nat.ltb_spec0 q (capacity xs)) as [B|B];
      cbn [Nat.eqb Nat.b2n];[|reflexivity].
    assert (E:before (m pp) q=starts xs q) by (destruct q;[reflexivity|cbn [before];apply P;lia]).
    rewrite E;reflexivity.
  - destruct (uniform_blocks c m 30 ltac:(cbn [c addr_cmd lane_program beforeE budget expression_bound plusE eqE ltE minusE Nat.add];lia));
     cbn [c addr_cmd width] in *;nia.
Qed.
Definition pair_bank {A} xs (pack:nat->tag->list A) (extract:A->nat) d k:=
  extract (nth (k mod 2) (fetch xs pack (origin xs (k/2))) d).
Definition column {A} xs (pack:nat->tag->list A) (extract:A->nat) d j:=
  extract (nth j (blocks xs pack 0 (capacity xs)++[d]) d).
Definition select_cmd xs qn src pairs dst pad:=let a:=ReadAt LeftBank Lane in Command qn src pairs dst
  (Publish Lane (Select (ltE a (Const (2*capacity xs))) (ReadAt RightBank a) (Const pad))).
Lemma column_effect {A} xs (pack:nat->tag->list A) (extract:A->nat) d qn src pairs dst m :
  slots_match xs pack ->agrees qn (m src) (address xs) ->
  agrees (2*capacity xs) (m pairs) (pair_bank xs pack extract d) ->
  let c:=select_cmd xs qn src pairs dst (extract d) in
  agrees qn (transition c m dst) (column xs pack extract d) /\legal_stage (as_stage c m) /\
  stage_work (as_stage c m)<=12*qn /\stage_span (as_stage c m)<=12.
Proof.
  intros M S P c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D].
  split;[|split;[exact L|]].
  - intros j J;change (transition c m (destination c) j=column xs pack extract d j);rewrite (D j J).
    cbn [c select_cmd lane_program incoming execute snd eval calculate ltE banks left_port right_port];rewrite S by assumption.
    unfold column;rewrite slot_word_correct by assumption;unfold address;set (q:=dense_slot xs j).
    destruct (Nat.ltb_spec0 j (starts xs (capacity xs))) as [B|B].
    + destruct (contains_dense xs j B) as [Q _];fold q in Q;rewrite (proj2 (Nat.ltb_lt _ _) Q).
      pose proof (offset_bit xs j B) as V;fold q in V;set (b:=j-starts xs q) in *.
      assert (E:2*q+b<2*capacity xs) by lia;rewrite (proj2 (Nat.ltb_lt _ _) E);cbn [Nat.eqb Nat.b2n];rewrite P by assumption.
      unfold pair_bank;replace (2*q+b) with (b+q*2) by lia;rewrite Nat.div_add,Nat.Div0.mod_add by lia;
        rewrite Nat.mod_small,Nat.div_small by lia;reflexivity.
    + unfold q;rewrite (empty_suffix xs j ltac:(lia)),!Nat.ltb_irrefl;reflexivity.
  - destruct (uniform_blocks c m 12 ltac:(cbn [c select_cmd lane_program budget expression_bound ltE Nat.add];lia));
     cbn [c select_cmd width] in *;nia.
Qed.
