From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMLayout RAMPlacement RAMFileLayout CompactRecords
 ClosedTarget MarkedCursor CompactMachine ParallelJudgments RecordRequests RecordDecision PRAMScan PRAMRadix PRAMDispatch PRAMFleet.
Import ListNotations.

Definition fee xs D a p k:=match nth_error (at_node xs D p) k with Some r=>charge xs D a r |None=>1 end.
Definition local_charge xs D a p :=fee xs D a p 0+fee xs D a p 1+fee xs D a p 2+fee xs D a p 3.
Definition window (f:nat->nat) p n:=fold_right (fun k m=>f k+m) 0 (seq p n).
Lemma window_cons f p n : window f p (S n)=f p+window f (S p) n. Proof. reflexivity. Qed.
Lemma window_app f p n m:window f p (n+m)=window f p n+window f (p+n) m.
Proof. unfold window;rewrite seq_app,fold_right_app;generalize (seq p n) as xs;intro xs;induction xs;cbn [fold_right];lia. Qed.
Lemma four_slots xs D a p k : k<4->weight xs D a (4*p+k)=fee xs D a p k.
Proof. intro K;unfold weight,slot,fee;replace (4*p+k) with (k+p*4) by lia;rewrite Nat.div_add,Nat.Div0.mod_add,Nat.div_small,Nat.mod_small by lia;reflexivity. Qed.
Lemma physical_mass xs D a : mass xs D a=window (local_charge xs D a) 0 (length xs).
Proof. unfold mass,slots;change (window (weight xs D a) 0 (4*length xs)=window (local_charge xs D a) 0 (length xs)).
  generalize (length xs) as n;intro n;induction n;[reflexivity|].
  replace (4*S n) with (4*n+4) by lia;replace (S n) with (n+1) by lia;rewrite !window_app,IHn;
    f_equal;replace (0+4*n) with (4*n) by lia;replace (0+n) with n by lia.
  rewrite !window_cons;change (window _ _ 0) with 0;unfold local_charge;replace (weight xs D a (4*n)) with (fee xs D a n 0) by
    (rewrite <-(four_slots xs D a n 0 ltac:(lia));now rewrite Nat.add_0_r).
  replace (S (4*n)) with (4*n+1) by lia;replace (S (4*n+1)) with (4*n+2) by lia;replace (S (4*n+2)) with (4*n+3) by lia;
    rewrite !four_slots by lia;lia.
Qed.
Lemma leaf_bill f p t : window f p (nodes (RAMInput.leaf t))=f p. Proof. unfold window;cbn;lia. Qed.
Lemma raw_charge xs D a p t : placed xs p (raw_node t) ->local_charge xs D a p=4.
Proof. intro X;unfold local_charge,fee,at_node;rewrite (known_tag _ _ _ X);destruct t;try destruct o;reflexivity. Qed.
Lemma raw_bill xs D a t :forall p,placed xs p (raw_node t)->window (local_charge xs D a) p (nodes (raw_node t))=4*size t.
Proof. induction t;intros p X;pose proof (raw_charge xs D a _ _ X) as K;try solve [cbn [raw_node];rewrite leaf_bill,K;reflexivity].
  pose proof (children_placed _ _ _ X) as [A [B _]];specialize (IHt1 _ A);specialize (IHt2 _ B);
    destruct o;cbn [raw_node nodes] in *;rewrite window_cons,window_app,K,IHt1,IHt2;cbn [size];lia.
Qed.
Lemma arrows_bill xs D a ys:forall p,placed xs p (arrows_node ys)->window (local_charge xs D a) p (nodes (arrows_node ys))=4*nodes (arrows_node ys).
Proof. induction ys as [|[k t] ys IH];intros p X;pose proof (known_tag _ _ _ X) as T;
    assert (O:local_charge xs D a p=4) by (unfold local_charge,fee,at_node;rewrite T;reflexivity).
  - cbn [arrows_node];rewrite leaf_bill,O;reflexivity.
  - pose proof (children_placed _ _ _ X) as [A [B _]];specialize (IH _ B);pose proof (raw_bill xs D a _ _ A) as U;
      cbn [arrows_node nodes];rewrite window_cons,window_app,O,IH,U,raw_length;lia.
Qed.
Lemma trail_bill xs D a l p:placed xs p (trail_node l)->window (local_charge xs D a) p (nodes (trail_node l))=4*nodes (trail_node l).
Proof. intro X;pose proof (known_tag _ _ _ X) as T;
    assert (O:local_charge xs D a p=4) by (unfold local_charge,fee,at_node;rewrite T;reflexivity).
  pose proof (children_placed _ _ _ X) as [A [B _]];pose proof (raw_bill xs D a _ _ A) as U;pose proof (arrows_bill xs D a _ _ B) as V;
    unfold trail_node;cbn [nodes];rewrite window_cons,window_app,O,U,V,raw_length;lia.
Qed.
Definition spill c:=match c with application_code _ b _ _=>size b|_=>0 end.
Lemma used_charge xs D a p c j :reads_raw xs a ->placed xs p (proof_node (use_code j c))->
  local_charge xs D a p<=4+spill c.
Proof.
  intros R X;unfold local_charge,fee,at_node;rewrite (known_tag _ _ _ X);cbn [proof_node top];destruct (is_pi _ _);[|reflexivity||cbn;lia].
  cbn [nth_error charge]. pose proof (located_child _ _ _ 0 (proof_node c) X eq_refl) as Z.
  unfold RecordRequests.source;rewrite (known_tag _ _ _ Z);destruct c;cbn [proof_node top spill];
   try (destruct name);cbn [top];try destruct (_<?_);try destruct (is_pi _ _);try lia.
  change (S (size (ordinary a (child xs (child xs p 0) 1)))+1+1+1<=4+size B).
  rewrite R with (t:=B);[lia|eapply (located_child _ _ _ 1 _ Z);reflexivity].
Qed.

Definition allowance c:=match c with
 |lambda_code _ B _=>4+size B |application_code A B _ _=>5+2*size A+size B
 |cast_code _ _ l r=>5+size (fst l)+path_cost l+path_cost r
 |use_code _ arg=>4+spill arg |_=>4 end.
Lemma proof_head xs D a c p:reads_raw xs a ->reads_paths xs a ->placed xs p (proof_node c) ->
  local_charge xs D a p<=allowance c.
Proof.
  intros R P X;destruct c;try solve [cbn [allowance];eapply used_charge;eassumption].
  all: unfold local_charge,fee,at_node;rewrite (known_tag _ _ _ X);try destruct name;
    cbn [proof_node top allowance nth_error charge fetch value size];try lia.
  - rewrite (R _ _ (located_child _ _ _ 1 (raw_node B) X eq_refl));lia.
  - rewrite (R _ _ (located_child _ _ _ 0 (raw_node A) X eq_refl)),(R _ _ (located_child _ _ _ 1 (raw_node B) X eq_refl));lia.
  - pose proof (located_child _ _ _ 2 (trail_node l) X eq_refl) as L;
      pose proof (located_child _ _ _ 3 (trail_node r) X eq_refl) as V;
      rewrite (R _ _ (located_child _ _ _ 0 (raw_node (fst l)) L eq_refl)),(P _ _ L),(P _ _ V);lia.
Qed.
Lemma proof_bill xs D a c:reads_raw xs a->reads_paths xs a->forall p,placed xs p (proof_node c)->
  window (local_charge xs D a) p (nodes (proof_node c))+spill c<=8*nodes (proof_node c).
Proof.
  intros R P;induction c;intros p X;pose proof (proof_head xs D a _ p R P X) as HR;
    pose proof (children_placed _ _ _ X) as Fields;try destruct name;
    cbn [proof_node children_of situated] in Fields;cbn [proof_node nodes spill allowance] in HR|-*.
  all: rewrite window_cons,?window_app,?window_app,?window_app;change (window _ _ 0) with 0 || idtac;
    repeat match goal with H:_ /\ _ |- _=>destruct H end;
    repeat match goal with H:forall p,placed ?xx p (proof_node ?c)->_, X:placed ?xx ?pos (proof_node ?c) |- _=>specialize (H pos X) end;
    repeat match goal with X:placed ?xx ?pos (raw_node ?t)|- _=>pose proof (raw_bill xs D a t _ X);clear X end;
    repeat match goal with X:placed ?xx ?pos (trail_node ?t)|- _=>pose proof (trail_bill xs D a t _ X);clear X end;
    rewrite ?Nat.add_assoc in *;try lia.
  all: rewrite ?raw_length,?path_length in *;try lia.
  unfold path_cost in *;lia.
Qed.
Lemma library_bill xs D a f:reads_raw xs a->reads_paths xs a->forall p,placed xs p (library_node f)->
  window (local_charge xs D a) p (nodes (library_node f))<=8*nodes (library_node f).
Proof.
  intros R P;induction f as [|f IH c T];intros p X;pose proof (known_tag _ _ _ X) as K.
  - cbn [library_node];rewrite leaf_bill;unfold local_charge,fee,at_node;rewrite K;reflexivity||cbn;lia.
  - assert (H:local_charge xs D a p=4+size T).
    { unfold local_charge,fee,at_node;rewrite K;cbn [library_node top nth_error charge value fetch];
        rewrite (R _ _ (located_child _ _ _ 2 (raw_node T) X eq_refl));lia. }
    destruct (children_placed _ _ _ X) as [U [B [V _]]];specialize (IH _ U);
     pose proof (proof_bill xs D a c R P _ B);pose proof (raw_bill xs D a T _ V);
      cbn [library_node nodes];rewrite window_cons,!window_app,H;rewrite ?Nat.add_assoc,?raw_length in *;fold library_node in *;lia.
Qed.
Theorem physical_file_budget xs D a f:CompactRecords.represents xs f ->reads_raw xs a ->reads_paths xs a->mass xs D a<=8*length xs.
Proof.
  intros File R P;apply file_offsets in File;assert (X:placed xs 0 (library_node f)) by (exists [];now rewrite File).
  assert (Len:length xs=nodes (library_node f)) by (rewrite File,emitted_size;cbn;lia).
  rewrite physical_mass,Len;apply (library_bill _ _ _ _ R P _ X).
Qed.
