From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Sorted Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork BatchMemory GroupedRanges
  PRAMScan PRAMRadix PRAMProgram PRAMState RadixMachine.
Import ListNotations.

Lemma flat_at {A h} (t:Routing.bank A h) d :forall i,i<2^h ->nth i (flatten t) d=read t i.
Proof. induction t;intros i I;cbn [flatten];[destruct i;cbn in *;auto;lia|].
  destruct (Nat.ltb_spec0 i (2^h));[rewrite read_l,app_nth1 by (rewrite ?flat_length;lia);auto|].
  rewrite app_nth2 by (rewrite flat_length;lia);rewrite flat_length;replace i with ((i-2^h)+2^h) at 2 by lia;
  rewrite read_r;apply IHt2;rewrite Nat.pow_succ_r' in I;lia.
Qed.
Lemma flat_indices h : flatten (tabulate h (fun i=>i))=seq 0 (2^h).
Proof.
  apply nth_ext with (d:=0) (d':=0);[now rewrite flat_length,length_seq|].
  intros i I;rewrite flat_length in I;rewrite flat_at,tabulate_read,seq_nth by auto;reflexivity.
Qed.
Lemma monotone_sorted (f:nat->nat) start n : (forall i j,start<=i<=j -> j<start+n ->f i<=f j) ->
  StronglySorted le (map f (seq start n)).
Proof.
  revert start;induction n;intros s M;cbn [seq map];constructor.
  - apply IHn;intros;apply M;lia.
  - apply Forall_forall;intros y Y;apply in_map_iff in Y as [j [<- I]];apply in_seq in I;apply M;lia.
Qed.
Lemma sorted_permutation xs ys : StronglySorted le xs -> StronglySorted le ys ->Permutation xs ys ->xs=ys.
Proof.
  intros U;revert ys;induction U as [|a xs S IH All];intros ys T P;[now apply Permutation_nil in P|].
  destruct ys as [|b ys];[now apply Permutation_length in P|];inversion T as [|? ? V Next];subst.
  assert (M:a=b).
  { pose proof (Permutation_in a P (or_introl eq_refl)) as A;pose proof (Permutation_in b (Permutation_sym P) (or_introl eq_refl)) as B.
    destruct A as [A|A],B as [B|B];try congruence;
      apply (proj1 (Forall_forall _ _) All) in B;apply (proj1 (Forall_forall _ _) Next) in A;lia. }
  subst b;f_equal;apply IH;auto;now apply Permutation_cons_inv in P.
Qed.
Definition initial h grp:=map (key (2^h) grp) (seq 0 (2^h)).
Definition ordered h grp:=map (keys h grp) (seq 0 (2^h)).
Lemma table_reads h grp : ordered h grp=map (key (2^h) grp) (flatten (order h grp)).
Proof.
  unfold ordered;apply nth_ext with (d:=0) (d':=0);[now rewrite !length_map,length_seq,flat_length|].
  intros i I;rewrite length_map,length_seq in I.
  rewrite (nth_indep _ _ (keys h grp 0)) by (rewrite length_map,length_seq;auto);
    rewrite (nth_indep (map _ (flatten _)) _ (key (2^h) grp 0)) by (rewrite length_map,flat_length;auto);
    rewrite !map_nth,seq_nth,flat_at by auto;reflexivity.
Qed.
Lemma grouping_sorted h grp : (forall i,i<2^h->grp i<2^h) ->
  radix (h+h) (initial h grp)=ordered h grp.
Proof.
  intros G;apply sorted_permutation.
  - apply radix_sorted;apply Forall_forall;intros y I;apply in_map_iff in I as [i [<- M]];apply in_seq in M;
    unfold key;rewrite Nat.pow_add_r;specialize (G i ltac:(lia));nia.
  - apply monotone_sorted;intros;eapply ordered_keys;lia.
  - eapply Permutation_trans;[apply Permutation_sym,radix_permutation|];rewrite table_reads;unfold initial;
      rewrite <-flat_indices at 1;apply Permutation_map,sort_permutation.
Qed.
Definition tag_bank n p q :=Command n p p q (Publish Lane (plusE (Calc Times (ReadAt LeftBank Lane) (Const n)) Lane)).
Definition construct h p q scratch :=let n:=2^h in tag_bank n p q::sorting n q scratch (h+h).
Theorem grouped_bank h p q scratch m grp : q<>scratch ->(forall i,i<2^h->grp i<2^h) ->
  agrees (2^h) (m p) grp ->let n:=2^h in let cs:=construct h p q scratch in
  agrees n (run cs m q) (keys h grp) /\ Forall legal_stage (history cs m) /\
  work (history cs m)<=n*(10+(h+h)*(40+16*scan_depth n)) /\ span (history cs m)<=10+(h+h)*(40+16*scan_depth n).
Proof.
  intros N W A n;set (s:=tag_bank n p q).
  destruct (command_lane s m ltac:(intros;reflexivity)) as [L D].
  assert (K:agrees n (transition s m q) (array (initial h grp))).
  { intros i I;change (transition s m (destination s) i=array (initial h grp) i);rewrite (D i I);unfold array,initial;
    rewrite (nth_indep _ _ (key (2^h) grp 0)) by (rewrite length_map,length_seq;exact I);rewrite map_nth,seq_nth by exact I;
    change (m p i*n+i=grp i*n+i);now rewrite A by auto. }
  pose proof (radix_run q scratch (h+h) (initial h grp) (transition s m) N) as X;
    assert (LEN:length (initial h grp)=n) by now unfold initial;rewrite ?length_map,?length_seq;auto.
  rewrite LEN in X;destruct (X K) as [V [J [B T]]];rewrite grouping_sorted in V by auto.
  unfold construct;fold n s;cbn [run history];split.
  - intros i I;rewrite (V i I);unfold array,ordered;rewrite (nth_indep _ _ (keys h grp 0)) by (rewrite length_map,length_seq;exact I);
    rewrite map_nth,seq_nth by exact I;reflexivity.
  - split;[constructor;auto|];rewrite work_cons,span_cons;pose proof (stage_work_bound (as_stage s m));pose proof (stage_span_bound (as_stage s m));
    cbn [as_stage s tag_bank local lanes lane_program width budget expression_bound plusE Nat.add] in H,H0;nia.
Qed.
