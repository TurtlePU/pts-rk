From Stdlib Require Import Arith.PeanoNat List Bool Lia Ring.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetShift NetAdd.
From PTSrk.ExplicitPTS Require PRAMScan.
Import ListNotations.

Definition columns t i := nth i (map decode (words t)) 0.
Lemma bits_size bs : copyable (stream bs) /\ height (stream bs)=S(length bs) /\
  agents (stream bs)=S(length bs).
Proof. induction bs; cbn; intuition auto using copyable. Qed.
Lemma bank_size w h t : regular h t -> width_bound w t ->
  copyable t /\ height t<=h+w+2 /\ agents t+1<=(w+3)*2^h.
Proof.
  induction 1 as [x|h l r L Il R Ir]; intros W; inversion W; subst.
  - match goal with |- context [stream ?xs] => destruct (bits_size xs) as [C [D A]] end.
    split; [now constructor|]. cbn [height agents Nat.pow]; lia.
  - destruct (Il ltac:(assumption)) as [Cl [Dl Al]], (Ir ltac:(assumption)) as [Cr [Dr Ar]].
    split; [now constructor|]. cbn [height agents]. rewrite Nat.pow_succ_r'; split; [lia|nia].
Qed.
Definition bounded x w := exists bs, x=stream bs /\ length bs<=w.
Lemma bounds_on_leaves h t : regular h t -> forall w,
  width_bound w t <-> Forall (fun x=>bounded x w) (words t).
Proof.
  induction 1; intro w0; cbn.
  - split.
    + inversion 1; subst; constructor; [eexists; eauto|constructor].
    + inversion 1; subst; match goal with H:bounded _ _ |- _ => destruct H as [? [-> H]] end; now constructor.
  - rewrite Forall_app, <-IHregular1, <-IHregular2; split.
    + inversion 1; subst; auto.
    + intros [? ?]; now constructor.
Qed.
Lemma zero_shape k w : regular k (zero_tree k) /\ width_bound w (zero_tree k) /\
  map decode (words (zero_tree k))=repeat 0 (2^k).
Proof.
  induction k as [|k [R [W E]]]; cbn [zero_tree].
  - repeat split; [constructor|change (width_bound w (Leaf (stream []))); constructor; cbn; lia].
  - split; [now constructor|]. split; [now constructor|]. cbn [words]; rewrite map_app,E,<-repeat_app.
    f_equal; rewrite Nat.pow_succ_r'; lia.
Qed.
Lemma nth_add xs ys i : length xs=length ys -> i<length xs ->
  nth i (map (fun p:nat*nat=>fst p+snd p) (combine xs ys)) 0=
  nth i xs 0+nth i ys 0.
Proof.
  revert ys i; induction xs; intros [|y ys] [|i] Len I; cbn in *;try lia;auto; apply IHxs; lia.
Qed.

(** The stage is a sequence of five nets. The stored bank is physically
    copied, the zero block is generated, the scratch bank is shifted,
    its displaced final block is erased and both operands are added.
    The controller connecting the five invocations is outside this relation. *)
Inductive scan_stage d k : tree -> tree -> nat -> nat -> Prop :=
| stage t orig scratch seed q discarded shifted answer cd cw zd zw sd sw ed ew ad aw :
  completes (Active Dup t []) cd cw [orig;scratch] ->
  completes (Active ZeroTree (count k) []) zd zw [seed] ->
  NetShift.rounds sd (Work Shift (count d) [scratch]) = (q,sw) ->
  readout q seed=Some (discarded,shifted) ->
  completes (Active Erase discarded []) ed ew [] ->
  completes (Active AddMap orig [shifted]) ad aw [answer] ->
  scan_stage d k t answer (cd+zd+sd+ed+ad) (cw+zw+sw+ew+aw).

Theorem scan_stage_correct d k h w t : d+k=h -> regular h t -> width_bound w t ->
  exists out span cost, scan_stage d k t out span cost /\ regular h out /\ width_bound (S w) out /\
    (forall i, i<2^h -> columns out i=PRAMScan.scan_round (2^k) (columns t) i) /\
    span<=4*(h+2)*(h+2)+8*(w+1) /\ cost<=(10*w+32)*2^h.
Proof.
  intros <- R W. destruct (zero_shape k w) as [Zr [Zw Ze]].
  destruct (bank_size w _ t R W) as [Copy [D A]].
  destruct (shift_blocks d k t R) as [q [Q Read]].
  destruct (Read (zero_tree k) Zr) as [last [shifted [Out [Rl [Rs E]]]]].
  pose proof (bounds_on_leaves _ _ R w) as Et; pose proof (bounds_on_leaves _ _ Zr w) as Ez.
  assert (Both:Forall (fun x=>bounded x w) (words shifted++words last)).
  { rewrite E; apply Forall_app; tauto. }
  apply Forall_app in Both as [Bs Bl].
  apply (proj2 (bounds_on_leaves _ _ Rs w)) in Bs; apply (proj2 (bounds_on_leaves _ _ Rl w)) in Bl.
  destruct (bank_size w _ _ Rl Bl) as [Cl [Dl Al]].
  destruct (add_bank _ _ _ R W _ Rs Bs) as [out [v [V [Ro [Wo [Sum Bv]]]]]].
  pose proof (shift_scan_operand d k t decode R _ Zr Ze) as
    [q' [last' [shifted' [Q' [Out' Index]]]]]. rewrite Q in Q'; inversion Q'; subst q'.
  rewrite Out in Out'; inversion Out'; subst last' shifted'.
  eexists out,_,_; split.
  - econstructor; [apply copy_exact;exact Copy|apply zero_generated|exact Q|exact Out|
        apply erase_exact;exact Cl|exact V].
  - split; [exact Ro|]. split; [exact Wo|]. split.
    + intros i I; unfold columns; rewrite Sum,nth_add.
      * rewrite Index by assumption; unfold PRAMScan.scan_round.
        destruct (_ <=? _); lia.
      * rewrite !length_map,(regular_length _ _ R),(regular_length _ _ Rs); reflexivity.
      * rewrite length_map,(regular_length _ _ R);exact I.
    + pose proof (shift_costs d) as [Ds Ws]; pose proof (generation_cost k) as [Dz Wz].
      assert (2^d<=2^(d+k)) by (apply Nat.pow_le_mono_r;lia).
      assert (2^k<=2^(d+k)) by (apply Nat.pow_le_mono_r;lia).
      split.
      * clear -D Dl Ds Dz. set (m:=d+k+2).
        assert (Kd:(k+2)*(k+2)<=m*m) by (apply Nat.mul_le_mono;unfold m;lia).
        assert (Dd:(d+2)*(d+2)<=m*m) by (apply Nat.mul_le_mono;unfold m;lia).
        assert (2*m<=m*m) by (change (2*m<=m*m);apply Nat.mul_le_mono_r;unfold m;lia).
        replace (4*m*m) with (4*(m*m)) by apply Nat.mul_assoc; unfold m in *; lia.
      * clear -A Al Bv Ws Wz H H0.
        assert (Mon:(w+3)*2^k<=(w+3)*2^(d+k)) by (apply Nat.mul_le_mono_l;lia).
        rewrite !Nat.mul_add_distr_r in A,Mon,Bv |- *. rewrite <-!Nat.mul_assoc in Bv |- *. lia.
Qed.

Inductive scan_stages h : nat -> tree -> tree -> nat -> nat -> Prop :=
| no_rounds input : scan_stages h 0 input input 0 0
| another r input t out d v sd sw :
  scan_stages h r input t d v -> scan_stage (h-r) r t out sd sw ->
  scan_stages h (S r) input out (d+sd) (v+sw).

Lemma stages_correct h w t : regular h t -> width_bound w t -> forall r, r<=h ->
  exists out d v, scan_stages h r t out d v /\ regular h out /\ width_bound (r+w) out /\
   (forall i, i<2^h -> columns out i=PRAMScan.scan (columns t) r i) /\
   d<=r*(4*(h+2)*(h+2)+8*(h+w+1)) /\ v<=r*((10*(h+w)+32)*2^h).
Proof.
  intros Reg W; induction r; intros Range.
  - exists t,0,0; split; [constructor|]; cbn; intuition.
  - destruct (IHr ltac:(lia)) as [u [d [v [S0 [Ru [Wu [F [D V]]]]]]]].
    destruct (scan_stage_correct (h-r) r h (r+w) u ltac:(lia) Ru Wu)
      as [out [sd [sw [Stage [Ro [Wo [Index [Ds Vs]]]]]]]].
    exists out,(d+sd),(v+sw); split; [econstructor; eauto|].
    split; [exact Ro|]. split; [exact Wo|]. split.
    + intros i I; rewrite Index by assumption; cbn [PRAMScan.scan].
      unfold PRAMScan.scan_round; destruct (_ <=? _); rewrite !F by lia; reflexivity.
    + split.
      *
        change (d+sd <= (4*(h+2)*(h+2)+8*(h+w+1)) + r*(4*(h+2)*(h+2)+8*(h+w+1))); lia.
      * assert ((10*(r+w)+32)*2^h <= (10*(h+w)+32)*2^h) by (apply Nat.mul_le_mono_r;lia).
        change (v+sw <= (10*(h+w)+32)*2^h + r*((10*(h+w)+32)*2^h)); lia.
Qed.
Theorem inclusive_prefix h w t : regular h t -> width_bound w t ->
  exists out d v, scan_stages h h t out d v /\
    (forall i, i<2^h -> columns out i=PRAMScan.prefix (columns t) (S i)) /\
    d<=h*(4*(h+2)*(h+2)+8*(h+w+1)) /\ v<=h*((10*(h+w)+32)*2^h).
Proof.
  intros R W. destruct (stages_correct _ _ _ R W h ltac:(lia)) as [out [d [v [S0 [_ [_ [F B]]]]]]].
  exists out,d,v; split; [exact S0|]. split; [|exact B].
  intros i I; rewrite F,PRAMScan.scan_segment by lia.
  replace (S i-2^h) with 0 by lia; cbn;lia.
Qed.
