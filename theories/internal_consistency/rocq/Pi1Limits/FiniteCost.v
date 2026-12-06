(** Source-relative bounds for the divisibility representation. The argument
    of [rectangle] is the largest coordinate, not a hierarchy level. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Uniform Require Import FiniteTable.
From AppendixA Require Import FiniteCodes.
From ModelData Require Table.
Import ListNotations.
Module D := ModelData.Table.

Lemma digit n : n <= tower n.
Proof. induction n;[reflexivity|pose proof(tower_step n);lia]. Qed.
Lemma power_digit n : n <= 2^n.
Proof. pose proof (Nat.pow_gt_lin_r 2 n ltac:(lia));lia. Qed.
Lemma sum_height a b h (A:a<=tower h)(B:b<=tower h) :
 a+b<=tower (2+h).
Proof.
 change (a+b<=2^2^tower h).
 eapply Nat.le_trans with (2*tower h);[lia|].
 destruct (tower h) as [|t];[lia|].
 rewrite Nat.pow_succ_r' at 1.
 assert (S t <= 2^t) by (pose proof(Nat.pow_gt_lin_r 2 t ltac:(lia));lia).
 eapply Nat.le_trans with (2^(S t));[rewrite Nat.pow_succ_r';lia|].
 apply Nat.pow_le_mono_r;[lia|apply power_digit].
Qed.
Lemma product_height a b h (A:a<=tower h)(B:b<=tower h):
 a*b<=tower (3+h).
Proof.
 change (a*b<=2^tower(2+h)).
 eapply Nat.le_trans with (2^a*2^b);[apply Nat.mul_le_mono;apply power_digit|].
 rewrite <-Nat.pow_add_r. apply Nat.pow_le_mono_r;[lia|now apply sum_height].
Qed.
Lemma power_height a b h (A:a<=tower h)(B:b<=tower h):
 a^b<=tower (4+h).
Proof.
 change (a^b<=2^tower(3+h)).
 eapply Nat.le_trans with ((2^a)^b);[apply Nat.pow_le_mono_l,power_digit|].
 rewrite <-Nat.pow_mul_r. apply Nat.pow_le_mono_r;[lia|now apply product_height].
Qed.
Lemma address_height i j h (I:i<=tower h)(J:j<=tower h):
 address i j<=tower(7+h).
Proof.
 unfold address;apply sum_height.
 - apply product_height;now apply sum_height.
 - eapply Nat.le_trans;[exact I|apply tower_mono;lia].
Qed.
Lemma factorial_bound n : factorial n<=n^n.
Proof.
 induction n as [|n ih];[reflexivity|].
 cbn [factorial]. rewrite Nat.pow_succ_r'. apply Nat.mul_le_mono_l.
 eapply Nat.le_trans;[exact ih|apply Nat.pow_le_mono_l;lia].
Qed.

Definition rectangle width test :=
 let xs:=seq 0 (S width) in
 flat_map (fun i=>map(address i)(filter(test i)xs)) xs.
Definition period width := factorial(address width width).
Definition payload width test := pack (period width) (rectangle width test).
Definition bill width := Nat.max (period width)
 (divisor (period width)(address width width) ^ (S width*S width)).

Lemma original k test :
 period(D.top k)=D.period k /\ payload(D.top k)test=D.payload k test.
Proof.
 split;[reflexivity|]. unfold payload,rectangle,D.payload,D.keys_for.
 assert (S(D.top k)=D.size k) by
   (unfold D.top,D.size;pose proof(tower_step k);lia).
 now rewrite H.
Qed.
Lemma keys_at width test i j :
 In(address i j)(rectangle width test) <-> i<=width /\ j<=width /\ test i j=true.
Proof.
 unfold rectangle;rewrite in_flat_map;split.
 - intros [x [xin key]]. apply in_map_iff in key as [y [eqn hit]].
   apply address_inj in eqn as [-> ->]. apply filter_In in hit as [yin ok].
   apply in_seq in xin,yin;intuition lia.
 - intros [hi [hj yes]]. exists i;split;[apply in_seq;lia|].
   apply in_map,filter_In;split;[apply in_seq;lia|assumption].
Qed.
Lemma key_bounds width test :
 Forall(fun p=>p<=address width width)(rectangle width test).
Proof.
 apply Forall_forall;intros p hit;apply in_flat_map in hit as [i [hi row]].
 apply in_map_iff in row as [j [<- hj]]. apply filter_In in hj as [hj _].
 apply in_seq in hi,hj;unfold address;nia.
Qed.
Theorem read width test i j (I:i<=width)(J:j<=width):
 Nat.divide (divisor(period width)(address i j))(payload width test) <-> test i j=true.
Proof.
 unfold payload;rewrite(read_pack _ (address width width)).
 - rewrite keys_at;tauto.
 - apply factorial_positive.
 - unfold address;nia.
 - intros;apply factorial_multiple;assumption.
 - apply key_bounds.
Qed.
Lemma payload_cost width test : payload width test <= bill width.
Proof.
 unfold bill,payload; eapply Nat.le_trans;[|apply Nat.le_max_r].
 eapply Nat.le_trans;[apply D.pack_limit,key_bounds|].
 apply Nat.pow_le_mono_r;[unfold divisor;lia|].
 unfold rectangle. set (xs:=seq 0(S width)).
 assert (n:length xs=S width) by apply length_seq.
 assert (rows:forall ys, length(flat_map (fun i=>map(address i)(filter(test i)xs))ys)
                           <=length ys*S width).
 { induction ys as [|i rest ih];[reflexivity|].
   cbn [flat_map length Nat.mul];rewrite length_app,length_map.
   pose proof(filter_length_le (test i) xs);lia. }
 specialize(rows xs);now rewrite n in rows.
Qed.
Lemma bill_height width h (fit:width<=tower h):
 bill width<=tower(22+h).
Proof.
 pose proof(address_height _ _ _ fit fit) as addr.
 assert (per:period width<=tower(11+h)).
 { unfold period;eapply Nat.le_trans;[apply factorial_bound|now apply power_height]. }
 assert (sw:S width<=tower(S h)) by (pose proof(tower_step h);lia).
 assert (sl:S(address width width)<=tower(11+h)).
 { eapply Nat.le_trans with (tower(S(7+h)));[pose proof(tower_step(7+h));lia|apply tower_mono;lia]. }
 assert (dv:divisor (period width)(address width width)<=tower(15+h)).
 { unfold divisor. apply (Nat.le_trans _ (S(tower(14+h))) _).
   - apply le_n_S;exact(product_height _ _ _ sl per).
   - exact(tower_step(14+h)). }
 unfold bill;apply Nat.max_lub;[eapply Nat.le_trans;[exact per|apply tower_mono;lia]|].
 eapply Nat.le_trans;[apply power_height with (h:=15+h);[exact dv|]|apply tower_mono;lia].
 eapply Nat.le_trans;[exact(product_height _ _ _ sw sw)|apply tower_mono;lia].
Qed.
Theorem model_bill x m : D.bill(x+m)<=tower(x+(m+23)).
Proof.
 replace(x+(m+23))with(22+S(x+m))by lia. set(k:=x+m).
 assert (radix:S(D.top k)=D.size k) by (unfold D.top,D.size;pose proof(tower_step k);lia).
 unfold D.bill;apply Nat.max_lub;[unfold D.size;apply tower_mono;lia|].
 rewrite <-radix. change (bill(D.top k)<=tower(22+S k)).
 apply bill_height. unfold D.top,D.size;lia.
Qed.
Print Assumptions read.
Print Assumptions payload_cost.
Print Assumptions model_bill.
