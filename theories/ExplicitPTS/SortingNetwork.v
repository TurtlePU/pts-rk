From Stdlib Require Import Arith.PeanoNat List Arith.Compare_dec Bool Lia Sorting.Permutation.
From Equations Require Import Equations.
From PTSrk.ExplicitPTS Require Import Routing.
Import ListNotations.

(** Aligned two-output compare/exchange. In a tie the left input goes to
    the min output. Ascending and descending merge use identical gates. *)
Definition small {A} (key : A -> nat) (a b : A) := if key a <=? key b then a else b.
Definition large {A} (key : A -> nat) (a b : A) := if key a <=? key b then b else a.
Fixpoint split_layer {A h} (key : A -> nat) (x : bank A h) : bank A h -> bank A h * bank A h :=
  match x in bank _ k return bank A k -> bank A k * bank A k with
  | lane a => fun y => (lane (small key a (datum y)),lane (large key a (datum y)))
  | fork l r => fun y => let '(ll,lh) := split_layer key l (left_bank y) in
      let '(rl,rh) := split_layer key r (right_bank y) in (fork ll rl,fork lh rh) end.
Fixpoint merge {A} h (key : A -> nat) (dir : bool) : bank A h -> bank A h :=
  match h with 0 => fun t => t | S k => fun t =>
    let '(lo,hi) := split_layer key (left_bank t) (right_bank t) in
    if dir then fork (merge k key dir lo) (merge k key dir hi)
    else fork (merge k key dir hi) (merge k key dir lo) end.
Fixpoint sort {A} h (key : A -> nat) (dir : bool) : bank A h -> bank A h :=
  match h with 0 => fun t => t | S k => fun t =>
    merge (S k) key dir (fork (sort k key true (left_bank t)) (sort k key false (right_bank t))) end.
Fixpoint read {A h} (t : bank A h) i := match t with lane a => a | @fork _ k l r =>
  if i <? 2^k then read l i else read r (i-2^k) end.
Lemma read_l {A h} (x y : bank A h) i : i<2^h -> read (fork x y) i = read x i.
Proof. cbn [read]; intros H; rewrite (proj2 (Nat.ltb_lt _ _) H); reflexivity. Qed.
Lemma read_r {A h} (x y : bank A h) i : read (fork x y) (i+2^h) = read y i.
Proof. cbn [read]; destruct (Nat.ltb_spec0 (i+2^h) (2^h)); [lia|f_equal;lia]. Qed.
Lemma layer_read {A h} key (x y : bank A h) : forall i,
  let '(lo,hi) := split_layer key x y in
  read lo i = small key (read x i) (read y i) /\ read hi i = large key (read x i) (read y i).
Proof.
  revert y; induction x; intros y i; first [dependent elimination y as [lane v] | dependent elimination y as [fork y1 y2]]; cbn [split_layer left_bank right_bank datum].
  - auto.
  - specialize (IHx1 y1); specialize (IHx2 y2).
    destruct (split_layer key x1 y1), (split_layer key x2 y2); cbn [read]; destruct (_ <? _); auto.
Qed.
Fixpoint flatten {A h} (t : bank A h) := match t with lane a => [a] | fork l r => flatten l ++ flatten r end.
Lemma interleave {A} (a b c d : list A) : Permutation ((a++b)++(c++d)) ((a++c)++(b++d)).
Proof. rewrite <- !app_assoc; apply Permutation_app_head, Permutation_app_swap_app. Qed.
Lemma layer_permutation {A h} key (x y : bank A h) :
  let '(lo,hi) := split_layer key x y in Permutation (flatten x++flatten y) (flatten lo++flatten hi).
Proof.
  revert y; induction x; intro y; first [dependent elimination y as [lane v] | dependent elimination y as [fork y1 y2]]; cbn [split_layer left_bank right_bank datum].
  - unfold small,large; destruct (_ <=? _); simpl; auto using Permutation_refl,perm_swap.
  - specialize (IHx1 y1); specialize (IHx2 y2); destruct (split_layer key x1 y1) as [a b],
      (split_layer key x2 y2) as [c d]; cbn [flatten].
    eapply Permutation_trans; [apply interleave|].
    eapply Permutation_trans; [apply Permutation_app; [exact IHx1|exact IHx2]|].
    apply interleave.
Qed.
Lemma merge_permutation {A} h key dir (t : bank A h) : Permutation (flatten t) (flatten (merge h key dir t)).
Proof.
  revert t; induction h; intro t; [apply Permutation_refl|].
  dependent elimination t as [fork l r]; pose proof (layer_permutation key l r).
  cbn [merge left_bank right_bank]; destruct (split_layer key l r) as [lo hi].
  destruct dir; cbn [flatten]; eapply Permutation_trans; [exact H|apply Permutation_app;apply IHh|exact H|].
  eapply Permutation_trans; [apply Permutation_app_comm|apply Permutation_app;apply IHh].
Qed.
Lemma sort_permutation {A} h key : forall dir (t : bank A h), Permutation (flatten t) (flatten (sort h key dir t)).
Proof.
  induction h; intros dir t; [reflexivity|]; dependent elimination t as [fork l r]; cbn [sort left_bank right_bank].
  eapply Permutation_trans; [|apply merge_permutation]; cbn [flatten]; apply Permutation_app; apply IHh.
Qed.

Definition circular {A h} key cut (t : bank A h) phase len :=
  forall i, i<2^h -> (key (read t i)<=cut <-> (i+phase) mod 2^h < len).
Definition sorted_cut {A h} (dir : bool) key cut (t : bank A h) len :=
  forall i, i<2^h -> (key (read t i)<=cut <-> if dir then i<len else 2^h-len<=i).
Lemma split_threshold {A} (key : A->nat) a b k :
  (key (small key a b)<=k <-> key a<=k \/ key b<=k) /\
  (key (large key a b)<=k <-> key a<=k /\ key b<=k).
Proof. unfold small,large; destruct (Nat.leb_spec (key a) (key b)); intuition lia. Qed.

(** The two positions at distance n have residues u and n+u, in some
    order, where u is their shared residue modulo n. *)
Lemma opposite_residues n x : 0<n -> let u := x mod n in
  (x mod (2*n) = u /\ (x+n) mod (2*n) = u+n) \/
  (x mod (2*n) = u+n /\ (x+n) mod (2*n) = u).
Proof.
  intros P u; set (v := x mod (2*n)).
  assert (V : v<2*n) by (apply Nat.mod_upper_bound;lia).
  assert (E : (x+n) mod (2*n) = (v+n) mod (2*n)) by (unfold v; symmetry; apply Nat.Div0.add_mod_idemp_l).
  assert (U : v mod n = u).
  { unfold v,u; replace (2*n) with (n*2) by lia; rewrite (Nat.Div0.mod_mul_r x n 2), (Nat.mul_comm n ((x/n) mod 2)), Nat.Div0.mod_add, Nat.Div0.mod_mod; reflexivity. }
  destruct (lt_dec v n).
  - rewrite Nat.mod_small in U by auto; left; fold v; rewrite E,Nat.mod_small by lia; lia.
  - set (r:=v-n); assert (R : r<n) by (unfold r;lia).
    assert (X : v = r+n) by (unfold r;lia).
    rewrite X in U; replace (r+n) with (r+1*n) in U by lia; rewrite Nat.Div0.mod_add, (Nat.mod_small r n R) in U.
    right; fold v; rewrite E; replace (v+n) with (r+1*(2*n)) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia; lia.
Qed.
Lemma half_circle n i phase z : 0<n -> z<=2*n ->
  (((i+phase) mod (2*n)<z \/ (i+n+phase) mod (2*n)<z) <->
      (i+(phase mod n)) mod n < Nat.min z n) /\
  (((i+phase) mod (2*n)<z /\ (i+n+phase) mod (2*n)<z) <->
      (i+(phase mod n)) mod n < z-n).
Proof.
  intros N Z; rewrite Nat.Div0.add_mod_idemp_r.
  replace (i+n+phase) with ((i+phase)+n) by lia.
  pose proof (Nat.mod_upper_bound (i+phase) n ltac:(lia));
    destruct (opposite_residues n (i+phase) N) as [[-> ->]|[-> ->]]; lia.
Qed.

Lemma halves {A h} key cut (l r : bank A h) phase len : len<=2^(S h) ->
  circular key cut (fork l r) phase len ->
  let '(lo,hi) := split_layer key l r in
  circular key cut lo (phase mod 2^h) (Nat.min len (2^h)) /\
  circular key cut hi (phase mod 2^h) (len-2^h).
Proof.
  intros K C; pose proof (layer_read key l r) as V; destruct (split_layer key l r) as [lo hi].
  set (n:=2^h); assert (N:0<n) by (unfold n;pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
  change (len<=2*n) in K; split; intros i I; fold n in I.
  all: pose proof (C i ltac:(change (i<2*n);lia)) as X;
    pose proof (C (i+n) ltac:(change (i+n<2*n);lia)) as Y;
    rewrite read_l in X by assumption; unfold n at 1 in Y; rewrite read_r in Y;
    destruct (V i) as [L H]; destruct (split_threshold key (read l i) (read r i) cut) as [O B].
  - rewrite L,O,X,Y; apply half_circle; auto.
  - rewrite H,B,X,Y; apply half_circle; auto.
Qed.
Lemma merge_sorted {A} h key cut : forall dir (t : bank A h) phase len,
  len<=2^h -> circular key cut t phase len -> sorted_cut dir key cut (merge h key dir t) len.
Proof.
  induction h; intros dir t phase len K C.
  - intros i I; cbn in I,K; replace i with 0 in * by lia; specialize (C 0 ltac:(simpl;lia)).
    cbn [Nat.pow] in C; rewrite Nat.mod_1_r in C; cbn [merge]; destruct dir; cbn [Nat.pow]; rewrite C; lia.
  - dependent elimination t as [fork l r]; rename h0 into h; cbn [merge left_bank right_bank].
    pose proof (halves key cut l r phase len K C) as H; destruct (split_layer key l r) as [lo hi]; destruct H as [L R].
    set (n:=2^h); change (len<=2*n) in K; fold n in L,R; assert (N:0<n) by (unfold n;pose proof (Nat.pow_nonzero 2 h ltac:(lia));lia).
    specialize (IHh dir); pose proof (IHh lo _ _ (Nat.le_min_r _ _) L) as O; pose proof (IHh hi (phase mod n) (len-n) ltac:(fold n;lia) R) as B.
    destruct dir; intros i I; change (i<2*n) in I; destruct (lt_dec i n).
    + rewrite read_l by assumption; specialize (O i l0); simpl in O |- *; lia.
    + replace i with ((i-n)+2^h) by (fold n;lia); rewrite read_r; specialize (B (i-n) ltac:(fold n;lia)); cbn in B |- *; fold n; lia.
    + rewrite read_l by assumption; specialize (B i l0); cbn in B |- *; fold n in B |- *; lia.
    + replace i with ((i-n)+2^h) by (fold n;lia); rewrite read_r; specialize (O (i-n) ltac:(fold n;lia)); cbn in O |- *; fold n in O |- *; lia.
Qed.

Lemma opposite_halves {A h} key cut (l r : bank A h) a b :
  a<=2^h -> b<=2^h -> sorted_cut true key cut l a -> sorted_cut false key cut r b ->
  circular key cut (fork l r) b (a+b).
Proof.
  intros X Y L R i I; set (n:=2^h) in *; change (i<2*n) in I.
  change (key (read (fork l r) i) <= cut <-> (i+b) mod (2*n) < a+b).
  destruct (lt_dec i n).
  - rewrite read_l by auto; specialize (L i l0); rewrite Nat.mod_small by lia; cbn in L; lia.
  - replace i with ((i-n)+2^h) at 1 by (fold n;lia); rewrite read_r; specialize (R (i-n) ltac:(fold n;lia)); cbn in R; fold n in R.
    destruct (lt_dec (i+b) (2*n)); [rewrite Nat.mod_small by lia;lia|].
    replace (i+b) with ((i+b-2*n)+1*(2*n)) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by lia; lia.
Qed.
Lemma sort_threshold {A} h key cut : forall dir (t : bank A h),
  exists len, len<=2^h /\ sorted_cut dir key cut (sort h key dir t) len.
Proof.
  induction h; intros dir t.
  - dependent elimination t as [lane v]; destruct (le_dec (key v) cut).
    + exists 1; split; [cbn;lia|intros i I; cbn [sort read Nat.pow] in *; destruct dir;lia].
    + exists 0; split; [cbn;lia|intros i I; cbn [sort read Nat.pow] in *; destruct dir;lia].
  - dependent elimination t as [fork l r]; rename h0 into h; cbn [sort left_bank right_bank].
    destruct (IHh true l) as [a [A0 L]], (IHh false r) as [b [B R]]; exists (a+b).
    assert (K : a+b<=2^S h) by (rewrite Nat.pow_succ_r';lia).
    split; [assumption|]; apply (merge_sorted _ _ _ _ _ b _ K),opposite_halves; auto.
Qed.
Fixpoint layers h := match h with 0 => 0 | S k => layers k + S k end.
Lemma triangular h : 2*layers h = h*(h+1).
Proof. induction h; cbn [layers];nia. Qed.
Theorem bitonic_sort {A} h key dir (t : bank A h) :
  let out := sort h key dir t in Permutation (flatten t) (flatten out) /\
  (forall i j, i<=j -> j<2^h ->
    if dir then key (read out i) <= key (read out j) else key (read out j) <= key (read out i)) /\
  2*layers h = h*(h+1).
Proof.
  intros out; split; [apply sort_permutation|]; split; [|apply triangular].
  intros i j I J; unfold out; destruct dir.
  - set (cut:=key (read (sort h key true t) j)); destruct (sort_threshold h key cut true t) as [z [B K]].
    apply (proj2 (K i ltac:(lia))); specialize (K j J); unfold cut in K; cbn beta iota in K; lia.
  - set (cut:=key (read (sort h key false t) i)); destruct (sort_threshold h key cut false t) as [z [B K]].
    apply (proj2 (K j J)); specialize (K i ltac:(lia)); unfold cut in K; cbn beta iota in K; lia.
Qed.
