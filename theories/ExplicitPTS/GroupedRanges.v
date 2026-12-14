From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Sorted Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork BatchMemory PRAMProgram PRAMScan.
Import ListNotations.

(** Sort by component and then by original address. Two simultaneous
    lower-bound queries delimit any physical interval of one component. *)
Definition key cap (group:nat->nat) i:=group i*cap+i.
Definition order h group:=sort h (key (2^h) group) true (tabulate h (fun i=>i)).
Definition keys h group i:=key (2^h) group (read (order h group) i).
Lemma ordered_keys h group i j : i<=j -> j<2^h -> keys h group i<=keys h group j.
Proof. exact (proj1 (proj2 (bitonic_sort h (key (2^h) group) true (tabulate h (fun i=>i)))) i j). Qed.
Lemma origin_range h grp : forall i,i<2^h -> read (order h grp) i<2^h.
Proof. intros i I;pose proof (proj2 (member_address (order h grp) _) (ex_intro _ i (conj I eq_refl))) as M.
  apply (Permutation_in _ (Permutation_sym (sort_permutation _ _ _ _))) in M.
  apply member_address in M as [u [U E]];rewrite tabulate_read in E by auto;lia. Qed.
Lemma includes_origin h grp j : j<2^h ->exists i,i<2^h /\ read (order h grp) i=j.
Proof.
  intro J;apply member_address;eapply Permutation_in;[apply sort_permutation|];apply member_address;
  exists j;split;auto;now apply tabulate_read.
Qed.
Lemma no_twice n f : (forall i,i<n -> f i<n) -> (forall j,j<n ->exists i,i<n /\ f i=j) ->
  forall i j,i<n -> j<n -> f i=f j -> i=j.
Proof.
  intros R O.
  assert (P:Permutation (map f (seq 0 n)) (seq 0 n)).
  { apply Permutation_sym,NoDup_Permutation_bis;[apply seq_NoDup|now rewrite length_map|].
    intros q I;apply in_seq in I;destruct (O q ltac:(lia)) as [u [U E]];rewrite <-E;apply in_map;apply in_seq;lia. }
  assert (D:NoDup (map f (seq 0 n))) by (eapply Permutation_NoDup;[apply Permutation_sym;exact P|apply seq_NoDup]).
  intros i j I J E;apply (proj1 (NoDup_nth_error _) D i j);[rewrite length_map,length_seq;auto|].
  rewrite !nth_error_map,!nth_error_seq,(proj2 (Nat.ltb_lt _ _) I),(proj2 (Nat.ltb_lt _ _) J);cbn;congruence.
Qed.
Definition split_at (f:nat->nat) (x:nat) lo hi :=
  let m:=lo+(hi-lo)/2 in if f m <? x then (S m,hi) else (lo,m).
Fixpoint lower fuel f x lo hi:=match fuel with 0=>lo|S k=>if lo <? hi then
  let '(l,r):=split_at f x lo hi in lower k f x l r else lo end.
Definition cut n f x l r:= l<=r<=n /\ (forall i,i<l -> f i<x) /\ (forall i,r<=i<n -> x<=f i).
Lemma locate fuel n f x : (forall i j,i<=j -> j<n -> f i<=f j) -> forall l r,
  cut n f x l r -> r-l<2^fuel -> let i:=lower fuel f x l r in cut n f x i i.
Proof.
  intros M;induction fuel as [|k IH];intros l r [B [L R]] K.
  - cbn [Nat.pow] in K;assert (r=l) by lia;subst;cbn [lower];unfold cut;intuition.
  - cbn [lower];destruct (Nat.ltb_spec0 l r);[|replace r with l in * by lia;unfold cut;intuition].
    unfold split_at;set (m:=l+(r-l)/2). pose proof (Nat.div_mod (r-l) 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound (r-l) 2 ltac:(lia));rewrite Nat.pow_succ_r' in K.
    assert (D:l<=m<r) by (unfold m;lia);destruct (Nat.ltb_spec0 (f m) x) as [V|V];apply IH;
      try (unfold m;lia);unfold cut;repeat split;auto;try lia.
    + intros i I;specialize (M i m ltac:(lia) ltac:(lia));lia.
    + intros i I;specialize (M m i ltac:(lia) ltac:(lia));lia.
Qed.
Definition bound h grp x:=lower (S h) (keys h grp) x 0 (2^h).
Lemma bound_spec h grp x : let z:=bound h grp x in cut (2^h) (keys h grp) x z z.
Proof. apply locate;[apply ordered_keys|unfold cut;intuition lia|rewrite Nat.pow_succ_r';pose proof (Nat.pow_nonzero 2 h);lia]. Qed.

Definition addresses h grp gp lo hi:=let l:=bound h grp (gp*2^h+lo) in let r:=bound h grp (gp*2^h+hi) in
  map (read (order h grp)) (seq l (r-l)).
Lemma key_window cap g gp lo hi i : i<cap -> lo<=hi<=cap ->
  (gp*cap+lo<=key cap g i<gp*cap+hi <-> g i=gp /\ lo<=i<hi).
Proof. intros I W; unfold key;split;[intros H;assert (g i=gp) by (destruct (Nat.lt_trichotomy (g i) gp) as [A|[A|A]];nia);split;[auto|nia]|intros [-> B];lia]. Qed.
Lemma addresses_inside h grp gp lo hi : lo<=hi<=2^h ->forall i,
  In i (addresses h grp gp lo hi) <-> grp i=gp /\ lo<=i<hi.
Proof.
  intro W;unfold addresses;set (n:=2^h);set (l:=bound h grp (gp*n+lo));set (r:=bound h grp (gp*n+hi)).
  pose proof (bound_spec h grp (gp*n+lo)) as [A [L U]];pose proof (bound_spec h grp (gp*n+hi)) as [B [M V]].
  fold n in A,L,U,B,M,V,W;fold l r in A,L,U,B,M,V;assert (LR:l<=r) by (destruct (Nat.lt_ge_cases r l);[specialize (L r ltac:(lia));specialize (V r ltac:(lia));lia|lia]).
  intro i;rewrite in_map_iff;split.
  - intros [j [<- J]];apply in_seq in J;apply (proj1 (key_window n _ _ _ _ _ (origin_range h grp j ltac:(fold n;lia)) W)).
    specialize (U j ltac:(lia));specialize (M j ltac:(lia));auto.
  - intros H;destruct (includes_origin h grp i ltac:(fold n;intuition lia)) as [j [J E]].
    exists j;split;auto;apply in_seq;pose proof (proj2 (key_window n grp gp lo hi i ltac:(intuition lia) W) H).
    unfold keys in L,V;fold n in L,V;split;[destruct (Nat.lt_ge_cases j l);[specialize (L j ltac:(lia));congruence || (rewrite E in L;lia)|lia]
      |destruct (Nat.lt_ge_cases j r);[lia|specialize (V j ltac:(lia));rewrite E in V;lia]].
Qed.
Lemma ordered_seq start n : StronglySorted lt (seq start n).
Proof. revert start;induction n;intros;cbn;constructor;auto;apply Forall_forall;intros y H;apply in_seq in H;lia. Qed.
Lemma increasing_image f start n : (forall i j,start<=i<j ->j<start+n ->f i<f j) ->StronglySorted lt (map f (seq start n)).
Proof.
  revert start;induction n;intros s M;cbn [seq map];constructor.
  - apply IHn;intros;apply M;lia.
  - apply Forall_forall;intros y Y;apply in_map_iff in Y as [j [<- J]];apply in_seq in J;apply M;lia.
Qed.
Lemma sorted_unique xs ys : StronglySorted lt xs -> StronglySorted lt ys ->
  (forall x,In x xs <-> In x ys) -> xs=ys.
Proof.
  intros S;revert ys;induction S as [|a xs S IH A];intros [|b ys] Q E;auto.
  - specialize (E b);cbn in E;tauto.
  - specialize (E a);cbn in E;tauto.
  - inversion Q as [|? ? T B];subst.
    assert (U:a=b).
    { pose proof (proj1 (E a) (or_introl eq_refl)) as X;pose proof (proj2 (E b) (or_introl eq_refl)) as Y.
      destruct X as [X|X],Y as [Y|Y];try congruence;
      apply (proj1 (Forall_forall _ _) A) in Y;apply (proj1 (Forall_forall _ _) B) in X;lia. }
    subst b;f_equal;apply IH;auto;intro q;specialize (E q);cbn in E;
    destruct (Nat.eq_dec a q) as [->|N];[split;intro M;[apply (proj1 (Forall_forall _ _) A) in M|apply (proj1 (Forall_forall _ _) B) in M];lia|tauto].
Qed.
Theorem grouped_range h grp gp lo hi : lo<=hi<=2^h ->
  addresses h grp gp lo hi=filter (fun i=>grp i=?gp) (seq lo (hi-lo)).
Proof.
  intro W;apply sorted_unique.
  - unfold addresses;apply increasing_image;intros i j I J.
    pose proof (bound_spec h grp (gp*2^h+lo)) as [A [L U]];pose proof (bound_spec h grp (gp*2^h+hi)) as [B [M V]].
    assert (j<bound h grp (gp*2^h+hi)) by lia.
    pose proof (U i ltac:(lia));pose proof (M j ltac:(lia));pose proof (ordered_keys h grp i j ltac:(lia) ltac:(lia)) as Ord.
    unfold keys in *;pose proof (origin_range h grp i ltac:(lia)) as Ri;pose proof (origin_range h grp j ltac:(lia)) as Rj.
    pose proof (proj1 (key_window _ grp gp lo hi _ Ri W) ltac:(lia)) as [S _];
    pose proof (proj1 (key_window _ grp gp lo hi _ Rj W) ltac:(lia)) as [T _].
    unfold key in Ord;rewrite S,T in Ord.
    pose proof (no_twice _ _ (origin_range h grp) (includes_origin h grp) i j ltac:(lia) ltac:(lia));lia.
  - apply PRAMRadix.filter_sorted_change with (R:=lt);[apply ordered_seq|auto].
  - intro i;rewrite addresses_inside by auto;rewrite filter_In,in_seq,Nat.eqb_eq;intuition lia.
Qed.
