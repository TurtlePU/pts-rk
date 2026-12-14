From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Intervals BlockNames PRAMScan PRAMNames PRAMProgram PRAMTables.
Import ListNotations.

(** Borrowing an interval changes a read address. The two endpoints
    determine all its subranges even when the underlying bank also
    contains other statements. *)
Lemma nested_slice {A} (text : list A) base n p k : p+k<=n ->
  slice (slice text base n) p k = slice text (base+p) k.
Proof.
  intro B; unfold slice; rewrite skipn_firstn_comm, firstn_firstn, skipn_skipn,
    Nat.min_l by lia; replace (p+base) with (base+p) by lia; reflexivity.
Qed.

Lemma nested_read {A} (text : list A) (d : A) base n p :
  p<n -> base+n<=length text -> nth p (slice text base n) d=nth (base+p) text d.
Proof.
  intros P B. unfold slice.
  assert (L : p<length (firstn n (skipn base text))) by (rewrite length_firstn,length_skipn; lia).
  pose proof (nth_error_nth' _ d L) as E. rewrite nth_error_firstn in E by lia.
  rewrite nth_error_skipn, (proj2 (Nat.ltb_lt _ _) P) in E; symmetry; now apply nth_error_nth.
Qed.

Lemma exact_length {A} (text : list A) b n : b+n<=length text -> length (slice text b n)=n.
Proof. unfold slice; intros; rewrite length_firstn,length_skipn; lia. Qed.

Lemma entire_suffix {A} (xs : list A) p : slice xs p (length xs-p)=skipn p xs.
Proof. unfold slice; apply firstn_all2; rewrite length_skipn; lia. Qed.

Definition same_range w text x y len :=
  match len with 0 => true | S _ => range_query w text x y len end.

Lemma same_range_spec w text x y len : PRAMNames.fits w text ->
  x+len<=length text -> y+len<=length text ->
  (same_range w text x y len=true <-> slice text x len=slice text y len).
Proof.
  intros F X Y; destruct len; [split; reflexivity|]; cbn [same_range]; apply range_query_correct; auto with arith.
Qed.

(** The levels occupy disjoint width-n rows. Division and modulus in
    [level_bank] describe their address layout; the lane code uses
    multiplication and addition to address each of the four reads. *)
Definition level_bank w text i :=
  let n:=length text in array (block_table w text (i/n)) (i mod n).

Lemma stored_name w text i h : i<length text ->
  level_bank w text (h*length text+i)=array (block_table w text h) i.
Proof.
  intros I; unfold level_bank; set (n:=length text); fold n in I.
  replace (h*n+i) with (i+h*n) by lia; rewrite Nat.div_add, Nat.mod_add by lia;
  rewrite Nat.div_small, Nat.mod_small by lia; reflexivity.
Qed.

Definition name_at n h i := ReadAt LeftBank (plusE (Calc Times (Const h) (Const n)) (Const i)).
Definition query_code n x y len :=
  let h:=Nat.log2 len in let d:=len-2^h in
  if len =? 0 then Publish Lane (Const 1) else
  Publish Lane (Select (eqE (name_at n h x) (name_at n h y))
                       (eqE (name_at n h (x+d)) (name_at n h (y+d))) (Const 0)).
Definition query_stage w text x y len := Stage 1 (banks (level_bank w text) empty)
  (query_code (length text) x y len) (fun _=>Nat.b2n (same_range w text x y len)).

Lemma query_legal w text x y len : PRAMNames.fits w text ->
  x+len<=length text -> y+len<=length text -> legal_stage (query_stage w text x y len).
Proof.
  intros F X Y; destruct len as [|l].
  - repeat split; intros; auto.
  - split; [intros i I; split; auto|intros; exact H1].
    cbn [query_stage query_code output write_at local inputs Nat.eqb execute eval eqE name_at
         plusE calculate banks fst snd same_range].
    pose proof (Nat.log2_spec (S l) ltac:(lia)) as K.
    pose proof (Nat.pow_nonzero 2 (Nat.log2 (S l)) ltac:(lia)).
    rewrite !stored_name by lia.
    unfold range_query, padded; rewrite (proj1 (valid_block_table _ _ _ F)).
    set (n:=length text); set (slack:=S l-2^Nat.log2 (S l)).
    assert (XB : x+slack<n) by (unfold slack,n; lia).
    assert (YB : y+slack<n) by (unfold slack,n; lia).
    rewrite (proj2 (Nat.ltb_lt x n) ltac:(unfold n;lia)),
      (proj2 (Nat.ltb_lt y n) ltac:(unfold n;lia)),
      (proj2 (Nat.ltb_lt _ _) XB),(proj2 (Nat.ltb_lt _ _) YB).
    unfold array; cbn [Nat.eqb]; destruct (nth x _ 0 =? nth y _ 0); reflexivity.
Qed.

Theorem indexed_query_cost w text x y len : PRAMNames.fits w text ->
  x+len<=length text -> y+len<=length text ->
  let s:=query_stage w text x y len in
  legal_stage s /\ stage_work s<=35 /\ stage_span s<=35 /\
  (output s 0=1 <-> slice text x len=slice text y len).
Proof.
  intros F X Y s; split; [now apply query_legal|].
  pose proof (stage_work_bound s) as A; pose proof (stage_span_bound s) as B.
  assert (U : budget (local s)<=35).
  { unfold s,query_stage; cbn [local]; unfold query_code; destruct (len=?0); cbn [budget expression_bound name_at eqE plusE Nat.max Nat.add]; lia. }
  change (stage_work s<=1*budget (local s)) in A.
  split; [lia|]; split; [lia|]; change (Nat.b2n (same_range w text x y len)=1 <-> _)
    || change (Nat.b2n (same_range w text x y len)=1 <-> slice text x len=slice text y len).
  rewrite <- (same_range_spec _ _ _ _ _ F X Y); now destruct (same_range w text x y len).
Qed.
