(** The literal forty-witness multiplication template has exactly the
    finite-array witness semantics used by the arithmetic argument. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Lia.
From Hw Require Import Syntax Theories EARelationalSemantics SumInterpretation
  SumArithmeticLaws SumAtomicArithmetic SumFiniteArithmetic SumRelationalSemantics
  SumMultiplicationWitnesses.
Import ListNotations.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque sum_rel_denote.

Fixpoint sum_rel_push_pairs M n (us vs : nat -> er_carrier M) rho : er_valuation M :=
  match n with
  | 0 => rho
  | S k => sum_rel_push_pairs M k (fun i => us (S i)) (fun i => vs (S i))
      (er_extend M (vs 0) (er_extend M (us 0) rho))
  end.

Lemma sum_rel_push_pairs_tail M n : forall us vs rho i,
  sum_rel_push_pairs M n us vs rho (2*n+i) = rho i.
Proof.
  induction n as [|n IH]; intros us vs rho i; [reflexivity|].
  cbn [sum_rel_push_pairs].
  replace (2*S n+i) with (2*n+S (S i)) by lia. rewrite IH. reflexivity.
Qed.

Lemma sum_rel_push_pairs_first M n : forall us vs rho i, i < n ->
  sum_rel_push_pairs M n us vs rho (2*(n-1-i)+1) = us i.
Proof.
  induction n as [|n IH]; intros us vs rho [|i] Hi; try lia.
  - cbn [sum_rel_push_pairs].
    replace (2*(S n-1-0)+1) with (2*n+1) by lia.
    rewrite sum_rel_push_pairs_tail. reflexivity.
  - cbn [sum_rel_push_pairs].
    replace (2*(S n-1-S i)+1) with (2*(n-1-i)+1) by lia.
    exact (IH (fun j => us (S j)) (fun j => vs (S j))
      (er_extend M (vs 0) (er_extend M (us 0) rho)) i ltac:(lia)).
Qed.

Lemma sum_rel_push_pairs_second M n : forall us vs rho i, i < n ->
  sum_rel_push_pairs M n us vs rho (2*(n-1-i)) = vs i.
Proof.
  induction n as [|n IH]; intros us vs rho [|i] Hi; try lia.
  - cbn [sum_rel_push_pairs].
    replace (2*(S n-1-0)) with (2*n+0) by lia.
    rewrite sum_rel_push_pairs_tail. reflexivity.
  - cbn [sum_rel_push_pairs].
    replace (2*(S n-1-S i)) with (2*(n-1-i)) by lia.
    exact (IH (fun j => us (S j)) (fun j => vs (S j))
      (er_extend M (vs 0) (er_extend M (us 0) rho)) i ltac:(lia)).
Qed.

Theorem sum_rel_many_pairs M D n c d rho p :
  sum_rel_many M D (concat (repeat [c;d] n)) rho p <->
  exists us vs : nat -> er_carrier M,
    (forall i, i < n -> D (us i) /\ er_order M (us i) c /\
      D (vs i) /\ er_order M (vs i) d) /\
    sum_rel_denote M D (sum_rel_push_pairs M n us vs rho) p.
Proof.
  revert rho. induction n as [|n IH]; intro rho.
  - cbn [repeat concat sum_rel_many sum_rel_push_pairs]. split.
    + intro H. exists (fun _ => er_default M), (fun _ => er_default M).
      split; [intros i Hi; lia|exact H].
    + intros [us [vs [_ H]]]. exact H.
  - cbn [repeat concat app sum_rel_many]. split.
    + intros [u [Hu [Huc [v [Hv [Hvd Hrest]]]]]].
      destruct (proj1 (IH (er_extend M v (er_extend M u rho))) Hrest) as [us [vs [Hbounds Hbody]]].
      exists (fun i => match i with 0 => u | S j => us j end),
        (fun i => match i with 0 => v | S j => vs j end). split.
      * intros [|i] Hi; [auto|apply Hbounds; lia].
      * exact Hbody.
    + intros [us [vs [Hbounds Hbody]]].
      destruct (Hbounds 0 ltac:(lia)) as [Hu [Huc [Hv Hvd]]].
      exists (us 0). split; [exact Hu|]. split; [exact Huc|].
      exists (vs 0). split; [exact Hv|]. split; [exact Hvd|].
      apply (proj2 (IH (er_extend M (vs 0) (er_extend M (us 0) rho)))).
      exists (fun i => us (S i)), (fun i => vs (S i)). split.
      * intros i Hi. apply Hbounds. lia.
      * exact Hbody.
Qed.

Lemma sum_bounded_tree_ext M D k xs ys out :
  (forall i, i < 2^k -> xs i = ys i) ->
  (sum_bounded_tree M D k xs out <-> sum_bounded_tree M D k ys out).
Proof.
  revert xs ys out. induction k as [|k IH]; intros xs ys out E; cbn [sum_bounded_tree].
  - now rewrite (E 0 ltac:(cbn; lia)).
  - assert (El : forall i, i < 2^k -> xs i = ys i) by
      (intros i Hi; apply E; cbn [Nat.pow]; lia).
    assert (Er : forall i, i < 2^k -> xs (2^k+i) = ys (2^k+i)) by
      (intros i Hi; apply E; cbn [Nat.pow]; lia).
    split; intros [u [Hu [Huo [v [Hv [Hvo [Huv [Hl Hr]]]]]]]];
      exists u; split; [exact Hu| |exact Hu|]; split; [exact Huo| |exact Huo|];
      exists v; split; [exact Hv| |exact Hv|]; split; [exact Hvo| |exact Hvo|];
      split; [exact Huv| |exact Huv|]; split.
    + exact (proj1 (IH xs ys u El) Hl).
    + exact (proj1 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) v Er) Hr).
    + exact (proj2 (IH xs ys u El) Hl).
    + exact (proj2 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) v Er) Hr).
Qed.

Definition sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2 :=
  er_extend M d2 (er_extend M d1 (er_extend M c2 (er_extend M c1
    (er_extend M b2 (er_extend M b1 (er_extend M a2 (er_extend M a1 rho))))))).

Lemma sum_rel_factors_tail M rho a1 a2 b1 b2 c1 c2 d1 d2 i :
  sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2 (8+i) = rho i.
Proof. reflexivity. Qed.

Lemma sum_rel_factors_left M rho a1 a2 b1 b2 c1 c2 d1 d2 i : i < 4 ->
  sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2 (7-i) = sum_four a1 a2 b1 b2 i.
Proof. intros Hi. destruct i as [|[|[|[|i]]]]; try reflexivity; lia. Qed.
Lemma sum_rel_factors_right M rho a1 a2 b1 b2 c1 c2 d1 d2 i : i < 4 ->
  sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2 (3-i) = sum_four c1 c2 d1 d2 i.
Proof. intros Hi. destruct i as [|[|[|[|i]]]]; try reflexivity; lia. Qed.

Lemma sum_rel_outputs_first M us vs rho i : i < 16 ->
  sum_rel_push_pairs M 16 us vs rho (31-2*i) = us i.
Proof.
  intro Hi. replace (31-2*i) with (2*(16-1-i)+1) by lia.
  apply sum_rel_push_pairs_first. exact Hi.
Qed.
Lemma sum_rel_outputs_second M us vs rho i : i < 16 ->
  sum_rel_push_pairs M 16 us vs rho (30-2*i) = vs i.
Proof.
  intro Hi. replace (30-2*i) with (2*(16-1-i)) by lia.
  apply sum_rel_push_pairs_second. exact Hi.
Qed.

Lemma sum_rel_outputs_lift M us vs rho a1 a2 b1 b2 c1 c2 d1 d2 t :
  sum_rel_term M (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (sum_lift_term 40 t) =
  sum_rel_term M rho t.
Proof. destruct t; reflexivity. Qed.

Lemma sum_rel_outputs_factor_left M us vs rho a1 a2 b1 b2 c1 c2 d1 d2 i : i < 16 ->
  sum_rel_term M (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (Var (39-i/4)) =
  sum_four a1 a2 b1 b2 (i/4).
Proof.
  intro Hi. assert (Hq : i/4 < 4) by (apply Nat.div_lt_upper_bound; lia).
  cbn [sum_rel_term]. replace (39-i/4) with (2*16+(7-i/4)) by lia.
  rewrite sum_rel_push_pairs_tail. apply sum_rel_factors_left, Hq.
Qed.
Lemma sum_rel_outputs_factor_right M us vs rho a1 a2 b1 b2 c1 c2 d1 d2 i : i < 16 ->
  sum_rel_term M (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (Var (35-i mod 4)) =
  sum_four c1 c2 d1 d2 (i mod 4).
Proof.
  intro Hi. assert (Hr : i mod 4 < 4) by (apply Nat.mod_upper_bound; lia).
  cbn [sum_rel_term]. replace (35-i mod 4) with (2*16+(3-i mod 4)) by lia.
  rewrite sum_rel_push_pairs_tail. apply sum_rel_factors_right, Hr.
Qed.

Definition sum_rel_outputs_body e f :=
  And (sum_conjunction
    (map (fun i => sum_product_split
      (Var (39-i/4)) (Var (35-i mod 4))
      (Var (31-2*i)) (Var (30-2*i))
      (sum_lift_term 40 e) (sum_lift_term 40 f)) (seq 0 16)))
    (And (sum_block 4 (fun i => Var (31-2*i)) (sum_lift_term 40 e))
      (sum_block 4 (fun i => Var (30-2*i)) (sum_lift_term 40 f))).
Definition sum_rel_outputs_formula e f :=
  sum_exists_many (concat (repeat [sum_lift_term 8 e;sum_lift_term 8 f] 16))
    (sum_rel_outputs_body e f).

Lemma sum_rel_conjunction_seq M (classic : sum_classical) (B : sum_basic_laws M)
    D rho n ps :
  sum_rel_denote M D rho (sum_conjunction (map ps (seq 0 n))) <->
  forall i, i < n -> sum_rel_denote M D rho (ps i).
Proof.
  rewrite (sum_rel_conjunction_denote M classic B), Forall_forall. split.
  - intros H i Hi. apply H. apply in_map. apply in_seq. lia.
  - intros H q Hq. apply in_map_iff in Hq as [i [<- Hi]]. apply H.
    apply in_seq in Hi. lia.
Qed.

Lemma sum_rel_output_piece_denote M (classic : sum_classical) D us vs rho
    a1 a2 b1 b2 c1 c2 d1 d2 e f i : i < 16 ->
  (sum_rel_denote M D (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2))
    (sum_product_split (Var (39-i/4)) (Var (35-i mod 4))
      (Var (31-2*i)) (Var (30-2*i)) (sum_lift_term 40 e) (sum_lift_term 40 f)) <->
   sum_product_piece M D (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4))
     (us i) (vs i) (sum_rel_term M rho e) (sum_rel_term M rho f)).
Proof.
  intro Hi. rewrite (sum_rel_product_split_denote M classic).
  rewrite (sum_rel_outputs_factor_left M us vs rho a1 a2 b1 b2 c1 c2 d1 d2 i Hi),
    (sum_rel_outputs_factor_right M us vs rho a1 a2 b1 b2 c1 c2 d1 d2 i Hi).
  rewrite !sum_rel_outputs_lift. cbn [sum_rel_term].
  rewrite (sum_rel_outputs_first M us vs _ i Hi), (sum_rel_outputs_second M us vs _ i Hi).
  reflexivity.
Qed.

Lemma sum_rel_output_tree_first M D us vs rho a1 a2 b1 b2 c1 c2 d1 d2 out :
  sum_bounded_tree M D 4 (fun i => sum_rel_term M (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (Var (31-2*i))) out <->
  sum_bounded_tree M D 4 us out.
Proof. apply sum_bounded_tree_ext. intros i Hi. apply sum_rel_outputs_first. exact Hi. Qed.
Lemma sum_rel_output_tree_second M D us vs rho a1 a2 b1 b2 c1 c2 d1 d2 out :
  sum_bounded_tree M D 4 (fun i => sum_rel_term M (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (Var (30-2*i))) out <->
  sum_bounded_tree M D 4 vs out.
Proof. apply sum_bounded_tree_ext. intros i Hi. apply sum_rel_outputs_second. exact Hi. Qed.

Local Opaque sum_bounded_tree sum_rel_push_pairs.

Theorem sum_rel_outputs_body_denote M (classic : sum_classical) (B : sum_basic_laws M)
    D us vs rho a1 a2 b1 b2 c1 c2 d1 d2 e f :
  sum_rel_denote M D (sum_rel_push_pairs M 16 us vs
    (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)) (sum_rel_outputs_body e f) <->
  (forall i, i < 16 -> sum_product_piece M D
      (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4))
      (us i) (vs i) (sum_rel_term M rho e) (sum_rel_term M rho f)) /\
    sum_bounded_tree M D 4 us (sum_rel_term M rho e) /\
    sum_bounded_tree M D 4 vs (sum_rel_term M rho f).
Proof.
  unfold sum_rel_outputs_body.
  rewrite (sum_rel_and M classic), (sum_rel_and M classic),
    (sum_rel_conjunction_seq M classic B).
  rewrite !(sum_rel_block_denote M classic).
  rewrite !sum_rel_outputs_lift, sum_rel_output_tree_first, sum_rel_output_tree_second.
  split; intros [Hpieces Htrees]; split; [|exact Htrees| |exact Htrees]; intros i Hi.
  - exact (proj1 (sum_rel_output_piece_denote M classic D us vs rho a1 a2 b1 b2 c1 c2 d1 d2 e f i Hi)
      (Hpieces i Hi)).
  - exact (proj2 (sum_rel_output_piece_denote M classic D us vs rho a1 a2 b1 b2 c1 c2 d1 d2 e f i Hi)
      (Hpieces i Hi)).
Qed.

Print Assumptions sum_rel_many_pairs.
Print Assumptions sum_rel_outputs_body_denote.

Lemma sum_rel_pair_bounds_map M rho n e f :
  map (sum_rel_term M rho) (concat (repeat [e;f] n)) =
  concat (repeat [sum_rel_term M rho e;sum_rel_term M rho f] n).
Proof. induction n; cbn [repeat concat map app]; [reflexivity|now rewrite IHn]. Qed.

Lemma sum_rel_factors_lift M rho a1 a2 b1 b2 c1 c2 d1 d2 t :
  sum_rel_term M (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2) (sum_lift_term 8 t) =
  sum_rel_term M rho t.
Proof. destruct t; reflexivity. Qed.

Theorem sum_rel_outputs_formula_denote M (classic : sum_classical) (B : sum_basic_laws M)
    D rho a1 a2 b1 b2 c1 c2 d1 d2 e f :
  sum_rel_denote M D (sum_rel_factors M rho a1 a2 b1 b2 c1 c2 d1 d2)
    (sum_rel_outputs_formula e f) <->
  exists us vs : nat -> er_carrier M,
    (forall i, i < 16 -> D (us i) /\ er_order M (us i) (sum_rel_term M rho e) /\
      D (vs i) /\ er_order M (vs i) (sum_rel_term M rho f) /\
      sum_product_piece M D (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4))
        (us i) (vs i) (sum_rel_term M rho e) (sum_rel_term M rho f)) /\
    sum_bounded_tree M D 4 us (sum_rel_term M rho e) /\
    sum_bounded_tree M D 4 vs (sum_rel_term M rho f).
Proof.
  unfold sum_rel_outputs_formula.
  rewrite (sum_rel_exists_many_denote M classic), sum_rel_pair_bounds_map,
    !sum_rel_factors_lift, sum_rel_many_pairs.
  apply sum_rel_ex_iff. intro us. apply sum_rel_ex_iff. intro vs.
  rewrite (sum_rel_outputs_body_denote M classic B).
  split.
  - intros [Hbounds [Hpieces Htrees]]. split; [|exact Htrees].
    intros i Hi. pose proof (Hbounds i Hi). pose proof (Hpieces i Hi). tauto.
  - intros [Hpieces Htrees]. split.
    + intros i Hi. pose proof (Hpieces i Hi). tauto.
    + split; [|exact Htrees]. intros i Hi. pose proof (Hpieces i Hi). tauto.
Qed.

Local Opaque sum_product_piece.

Theorem sum_rel_multiplication_formula_denote M (classic : sum_classical)
    (B : sum_basic_laws M) D rho a b c d e f :
  sum_rel_denote M D rho (sum_multiplication_formula a b c d e f) <->
  sum_pair_multiplication M D (sum_rel_term M rho a) (sum_rel_term M rho b)
    (sum_rel_term M rho c) (sum_rel_term M rho d) (sum_rel_term M rho e) (sum_rel_term M rho f).
Proof.
  change (sum_rel_denote M D rho
    (sum_exists_many [a;a;b;b;c;c;d;d]
      (And (sum_four_splits a b c d) (sum_rel_outputs_formula e f))) <->
    sum_pair_multiplication M D (sum_rel_term M rho a) (sum_rel_term M rho b)
      (sum_rel_term M rho c) (sum_rel_term M rho d) (sum_rel_term M rho e) (sum_rel_term M rho f)).
  rewrite (sum_rel_exists_many_denote M classic). cbn [map sum_rel_many].
  setoid_rewrite (sum_rel_and M classic).
  setoid_rewrite (sum_rel_outputs_formula_denote M classic B).
  unfold sum_four_splits. setoid_rewrite (sum_rel_conjunction_denote M classic B).
  repeat setoid_rewrite Forall_cons_iff. try rewrite Forall_nil_iff.
  setoid_rewrite sum_rel_addition. setoid_rewrite sum_rel_lift_eight.
  unfold sum_pair_multiplication, sum_split.
  cbn [sum_rel_term er_extend].
  repeat setoid_rewrite sum_rel_pull_exists.
  do 10 (apply sum_rel_ex_iff; intro).
  intuition.
Qed.

Print Assumptions sum_rel_outputs_formula_denote.
Print Assumptions sum_rel_multiplication_formula_denote.
