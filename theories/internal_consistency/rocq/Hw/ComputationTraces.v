(** Bounded finite computation traces over binary natural numbers.

    The auxiliary trace is stored in reverse chronological order: field zero
    is the latest state, and field [n] is the initial state after [n] steps.
    Width and length are external parameters, as in [BitAccess]. These are
    constructive metatheoretic results; the separate MM0 development supplies
    the object-theoretic EA proofs. No version-one proof encoding changes. *)
From Stdlib Require Import Lists.List Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import BinaryCodec BitAccess.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Fixpoint iterate (f : N -> N) (n : nat) (a : N) : N :=
  match n with O => a | S k => f (iterate f k a) end.

(** The recursive result is bound once and its head is the current state.
    The executable construction does not recompute each prior iterate. *)
Fixpoint trace_states (f : N -> N) (n : nat) (a : N) : list N :=
  match n with
  | O => [a]
  | S k => let states := trace_states f k a in f (hd 0 states) :: states
  end.

Definition packed_trace (f : N -> N) (width n : nat) (a : N) : N :=
  pack_fields width (trace_states f n a).

Theorem iterate_shift f n a : iterate f (S n) a = iterate f n (f a).
Proof. induction n; [reflexivity |]. change (f (iterate f (S n) a) = f (iterate f n (f a))). now rewrite IHn. Qed.

Theorem iterate_add f n m a :
  iterate f (n + m) a = iterate f m (iterate f n a).
Proof.
  induction m as [|m IH].
  - now rewrite Nat.add_0_r.
  - rewrite Nat.add_succ_r. cbn [iterate]. now rewrite IH.
Qed.

Theorem trace_states_length f n a : length (trace_states f n a) = S n.
Proof. induction n; cbn [trace_states length]; auto. Qed.

Theorem trace_states_head f n a : hd 0 (trace_states f n a) = iterate f n a.
Proof. induction n; cbn [trace_states hd iterate]; [reflexivity | now rewrite IHn]. Qed.

Theorem trace_states_succ f n a :
  trace_states f (S n) a = iterate f (S n) a :: trace_states f n a.
Proof. cbn [trace_states iterate]. now rewrite trace_states_head. Qed.

Theorem trace_states_nth f n a i :
  (i <= n)%nat -> nth i (trace_states f n a) 0 = iterate f (n - i) a.
Proof.
  revert i. induction n as [|n IH]; intros [|i] Hi.
  - reflexivity.
  - lia.
  - rewrite trace_states_succ. cbn [nth]. now rewrite Nat.sub_0_r.
  - rewrite trace_states_succ. cbn [nth]. apply IH. lia.
Qed.

Theorem trace_states_initial f n a : nth n (trace_states f n a) 0 = a.
Proof. rewrite trace_states_nth by lia. now rewrite Nat.sub_diag. Qed.

Theorem trace_states_beyond f n a i :
  (n < i)%nat -> nth i (trace_states f n a) 0 = 0.
Proof. intro Hi. apply nth_overflow. rewrite trace_states_length. lia. Qed.

Theorem trace_states_transition f n a i :
  (i < n)%nat ->
  nth i (trace_states f n a) 0 = f (nth (S i) (trace_states f n a) 0).
Proof.
  intro Hi. rewrite !trace_states_nth by lia.
  replace (n - i)%nat with (S (n - S i)) by lia. reflexivity.
Qed.

Theorem iterate_bounded f B n a :
  a <= B -> (forall x, x <= B -> f x <= B) -> iterate f n a <= B.
Proof. intros Ha Hf. induction n; cbn [iterate]; auto. Qed.

Theorem trace_states_bounded f B n a :
  a <= B -> (forall x, x <= B -> f x <= B) ->
  Forall (fun x => x <= B) (trace_states f n a).
Proof.
  intros Ha Hf. induction n as [|n IH].
  - cbn [trace_states]. constructor; [exact Ha | constructor].
  - rewrite trace_states_succ. constructor; [now apply iterate_bounded | exact IH].
Qed.

Theorem trace_states_digits f B width n a :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  digits_bounded (field_base width) (trace_states f n a).
Proof.
  intros Ha Hw Hf. eapply Forall_impl with (P := fun x => x <= B); [|now apply trace_states_bounded].
  intros x Hx. lia.
Qed.

Theorem packed_trace_bound f B width n a :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  packed_trace f width n a < pow2 (width * S n).
Proof.
  intros Ha Hw Hf. unfold packed_trace.
  pose proof (@pack_fields_bound width (trace_states f n a) (@trace_states_digits f B width n a Ha Hw Hf)) as H.
  now rewrite trace_states_length in H.
Qed.

Theorem packed_trace_field f B width n a i :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  (i <= n)%nat ->
  field_at width (packed_trace f width n a) i = iterate f (n - i) a.
Proof.
  intros Ha Hw Hf Hi. unfold packed_trace.
  rewrite field_at_pack by (now apply trace_states_digits with (B := B)).
  now apply trace_states_nth.
Qed.

Theorem packed_trace_current f B width n a :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  field_at width (packed_trace f width n a) 0 = iterate f n a.
Proof.
  intros Ha Hw Hf. rewrite (@packed_trace_field f B width n a 0%nat Ha Hw Hf) by lia.
  now rewrite Nat.sub_0_r.
Qed.

Theorem packed_trace_initial f B width n a :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  field_at width (packed_trace f width n a) n = a.
Proof.
  intros Ha Hw Hf. rewrite (@packed_trace_field f B width n a n Ha Hw Hf) by lia.
  now rewrite Nat.sub_diag.
Qed.

Theorem packed_trace_beyond f B width n a i :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  (n < i)%nat -> field_at width (packed_trace f width n a) i = 0.
Proof.
  intros Ha Hw Hf Hi. unfold packed_trace.
  rewrite field_at_pack by (now apply trace_states_digits with (B := B)).
  now apply trace_states_beyond.
Qed.

Theorem packed_trace_unpack f B width n a :
  a <= B -> B < field_base width -> (forall x, x <= B -> f x <= B) ->
  unpack_fields width (S n) (packed_trace f width n a) = trace_states f n a.
Proof.
  intros Ha Hw Hf. unfold packed_trace.
  rewrite <- (trace_states_length f n a). apply unpack_pack_fields.
  now apply trace_states_digits with (B := B).
Qed.

(** The relational specification admits nondeterministic transitions.
    [R old new] is evaluated on adjacent fields in chronological direction. *)
Definition bounded_trace (R : N -> N -> Prop) (B : N) (width n : nat)
    (a code : N) : Prop :=
  code < pow2 (width * S n) /\
  field_at width code n = a /\
  (forall i, (i <= n)%nat -> field_at width code i <= B) /\
  (forall i, (i < n)%nat ->
     R (field_at width code (S i)) (field_at width code i)).

Theorem packed_trace_correct R f B width n a :
  a <= B -> B < field_base width ->
  (forall x, x <= B -> f x <= B) ->
  (forall x, x <= B -> R x (f x)) ->
  bounded_trace R B width n a (packed_trace f width n a).
Proof.
  intros Ha Hw Hf HR. unfold bounded_trace. split.
  - now apply packed_trace_bound with (B := B).
  - split; [now apply packed_trace_initial with (B := B) |]. split.
    + intros i Hi. rewrite (@packed_trace_field f B width n a i Ha Hw Hf Hi).
      now apply iterate_bounded.
    + intros i Hi. rewrite !(@packed_trace_field f B width n a) by auto with arith.
      replace (n - i)%nat with (S (n - S i)) by lia. cbn [iterate].
      apply HR. now apply iterate_bounded.
Qed.

Definition list_trace (R : N -> N -> Prop) (B : N) (n : nat)
    (a : N) (states : list N) : Prop :=
  length states = S n /\ nth n states 0 = a /\
  Forall (fun x => x <= B) states /\
  (forall i, (i < n)%nat -> R (nth (S i) states 0) (nth i states 0)).

Lemma list_trace_nth_bound R B n a states i :
  list_trace R B n a states -> (i <= n)%nat -> nth i states 0 <= B.
Proof.
  intros [Hlen [_ [Hbound _]]] Hi.
  rewrite Forall_forall in Hbound. apply Hbound, nth_In. lia.
Qed.

Theorem list_trace_exists R B n a :
  a <= B -> (forall x, x <= B -> exists y, y <= B /\ R x y) ->
  exists states, list_trace R B n a states.
Proof.
  intros Ha HR. induction n as [|n [states IH]].
  - exists [a]. unfold list_trace. split; [reflexivity |].
    split; [reflexivity |]. split.
    + constructor; [exact Ha | constructor].
    + intros i Hi. lia.
  - destruct (HR (nth 0 states 0) (@list_trace_nth_bound R B n a states 0%nat IH ltac:(lia)))
      as [next [Hnext Hstep]].
    destruct IH as [Hlen [Hlast [Hbound Hsteps]]].
    exists (next :: states). unfold list_trace.
    split; [cbn; now rewrite Hlen |].
    split; [exact Hlast |]. split; [now constructor |].
    intros [|i] Hi.
    + cbn [nth]. destruct states; [cbn in Hlen; discriminate | exact Hstep].
    + cbn [nth]. apply Hsteps. lia.
Qed.

Theorem list_trace_pack R B width n a states :
  B < field_base width -> list_trace R B n a states ->
  bounded_trace R B width n a (pack_fields width states).
Proof.
  intros Hw Htrace. destruct Htrace as [Hlen [Hlast [Hbound Hsteps]]].
  assert (Hd : digits_bounded (field_base width) states).
  { eapply Forall_impl with (P := fun x => x <= B); [|exact Hbound]. intros x Hx. lia. }
  unfold bounded_trace. split.
  - pose proof (@pack_fields_bound width states Hd) as H. now rewrite Hlen in H.
  - rewrite !field_at_pack by exact Hd. split; [exact Hlast |]. split.
    + intros i Hi. rewrite field_at_pack by exact Hd.
      rewrite Forall_forall in Hbound. apply Hbound, nth_In. lia.
    + intros i Hi. rewrite !field_at_pack by exact Hd. now apply Hsteps.
Qed.

(** Prop-valued totality suffices for this finite existence theorem.
    No choice principle is used, and no function is extracted from [R]. *)
Theorem bounded_trace_exists R B width n a :
  a <= B -> B < field_base width ->
  (forall x, x <= B -> exists y, y <= B /\ R x y) ->
  exists code, bounded_trace R B width n a code.
Proof.
  intros Ha Hw HR. destruct (@list_trace_exists R B n a Ha HR) as [states Hs].
  exists (pack_fields width states). now apply list_trace_pack with (B := B).
Qed.

Theorem bounded_trace_capacity R B width n a code :
  bounded_trace R B width n a code -> code < pow2 (width * S n).
Proof. intros [H _]. exact H. Qed.

Theorem bounded_trace_initial R B width n a code :
  bounded_trace R B width n a code -> field_at width code n = a.
Proof. intros [_ [H _]]. exact H. Qed.

Theorem bounded_trace_state R B width n a code i :
  bounded_trace R B width n a code ->
  (i <= n)%nat -> field_at width code i <= B.
Proof. intros [_ [_ [H _]]]. exact (H i). Qed.

Theorem bounded_trace_step R B width n a code i :
  bounded_trace R B width n a code -> (i < n)%nat ->
  R (field_at width code (S i)) (field_at width code i).
Proof. intros [_ [_ [_ H]]]. exact (H i). Qed.

Lemma bounded_trace_function_time f B width n a code j :
  bounded_trace (fun x y => y = f x) B width n a code ->
  (j <= n)%nat -> field_at width code (n - j) = iterate f j a.
Proof.
  intros [_ [Hinit [_ Hsteps]]] Hj. induction j as [|j IH].
  - now rewrite Nat.sub_0_r.
  - assert (Hj' : (j <= n)%nat) by lia.
    specialize (IH Hj').
    specialize (Hsteps (n - S j)%nat ltac:(lia)).
    replace (S (n - S j)) with (n - j)%nat in Hsteps by lia.
    cbn [iterate]. now rewrite <- IH.
Qed.

Theorem bounded_trace_function_field f B width n a code i :
  bounded_trace (fun x y => y = f x) B width n a code ->
  (i <= n)%nat -> field_at width code i = iterate f (n - i) a.
Proof.
  intros H Hi. pose proof (@bounded_trace_function_time f B width n a code (n - i)%nat H ltac:(lia)) as E.
  replace (n - (n - i))%nat with i in E by lia. exact E.
Qed.

Lemma unpack_fields_nth width count code i :
  (i < count)%nat -> nth i (unpack_fields width count code) 0 = field_at width code i.
Proof.
  revert code i. induction count as [|count IH]; intros code [|i] Hi; try lia.
  - reflexivity.
  - unfold unpack_fields in *. cbn [unpack_digits nth].
    rewrite IH by lia. reflexivity.
Qed.

Theorem bounded_trace_function_unique f B width n a left right :
  bounded_trace (fun x y => y = f x) B width n a left ->
  bounded_trace (fun x y => y = f x) B width n a right -> left = right.
Proof.
  intros Hl Hr.
  assert (Hu : unpack_fields width (S n) left = unpack_fields width (S n) right).
  { apply nth_ext with (d := 0) (d' := 0).
    - unfold unpack_fields. now rewrite !unpack_digits_length.
    - intros i Hi. unfold unpack_fields in Hi. rewrite unpack_digits_length in Hi.
      rewrite !unpack_fields_nth by lia.
      rewrite (@bounded_trace_function_field f B width n a left i Hl), (@bounded_trace_function_field f B width n a right i Hr) by lia.
      reflexivity. }
  rewrite <- (@pack_unpack_fields width (S n) left (bounded_trace_capacity Hl)).
  rewrite <- (@pack_unpack_fields width (S n) right (bounded_trace_capacity Hr)). now rewrite Hu.
Qed.

(** A relation need only be single-valued on its bounded state space.
    This uniqueness result neither chooses a total function nor requires a
    decision procedure for the transition relation. *)
Lemma bounded_trace_deterministic_time R B width n a left right j :
  (forall x y z, x <= B -> y <= B -> z <= B -> R x y -> R x z -> y = z) ->
  bounded_trace R B width n a left -> bounded_trace R B width n a right ->
  (j <= n)%nat -> field_at width left (n - j) = field_at width right (n - j).
Proof.
  intros HD Hl Hr Hj. induction j as [|j IH].
  - rewrite Nat.sub_0_r, (bounded_trace_initial Hl), (bounded_trace_initial Hr).
    reflexivity.
  - assert (Hj' : (j <= n)%nat) by lia. specialize (IH Hj').
    pose proof (@bounded_trace_step R B width n a left (n - S j)%nat Hl ltac:(lia)) as Hleft.
    pose proof (@bounded_trace_step R B width n a right (n - S j)%nat Hr ltac:(lia)) as Hright.
    replace (S (n - S j)) with (n - j)%nat in Hleft, Hright by lia.
    rewrite <- IH in Hright.
    apply (HD (field_at width left (n - j))); try assumption.
    + eapply bounded_trace_state; [exact Hl | lia].
    + eapply bounded_trace_state; [exact Hl | lia].
    + eapply bounded_trace_state; [exact Hr | lia].
Qed.

Theorem bounded_trace_deterministic_fields R B width n a left right i :
  (forall x y z, x <= B -> y <= B -> z <= B -> R x y -> R x z -> y = z) ->
  bounded_trace R B width n a left -> bounded_trace R B width n a right ->
  (i <= n)%nat -> field_at width left i = field_at width right i.
Proof.
  intros HD Hl Hr Hi.
  pose proof (@bounded_trace_deterministic_time R B width n a left right
    (n - i)%nat HD Hl Hr ltac:(lia)) as H.
  replace (n - (n - i))%nat with i in H by lia. exact H.
Qed.

Theorem bounded_trace_deterministic_unique R B width n a left right :
  (forall x y z, x <= B -> y <= B -> z <= B -> R x y -> R x z -> y = z) ->
  bounded_trace R B width n a left -> bounded_trace R B width n a right -> left = right.
Proof.
  intros HD Hl Hr.
  assert (Hu : unpack_fields width (S n) left = unpack_fields width (S n) right).
  { apply nth_ext with (d := 0) (d' := 0).
    - unfold unpack_fields. now rewrite !unpack_digits_length.
    - intros i Hi. unfold unpack_fields in Hi. rewrite unpack_digits_length in Hi.
      rewrite !unpack_fields_nth by lia.
      apply (@bounded_trace_deterministic_fields R B width n a left right i HD Hl Hr).
      lia. }
  rewrite <- (@pack_unpack_fields width (S n) left (bounded_trace_capacity Hl)).
  rewrite <- (@pack_unpack_fields width (S n) right (bounded_trace_capacity Hr)). now rewrite Hu.
Qed.

Theorem iterate_halving n a : iterate N.div2 n a = halve_steps n a.
Proof.
  revert a. induction n as [|n IH]; intro a; [reflexivity |].
  rewrite iterate_shift. cbn [halve_steps]. apply IH.
Qed.

Lemma halving_decreases a : N.div2 a <= a.
Proof.
  apply (@n_quot_graph_bound a 2 (N.div2 a) ltac:(discriminate)).
  apply n_half_graph_quot, n_half_graph_iff. reflexivity.
Qed.

Definition halving_trace (width n : nat) (a : N) : N :=
  packed_trace N.div2 width n a.

Theorem halving_trace_correct width n a :
  a < field_base width ->
  bounded_trace n_half_graph a width n a (halving_trace width n a).
Proof.
  intro Hw. apply packed_trace_correct; [lia | exact Hw | |].
  - intros x Hx. pose proof (halving_decreases x). lia.
  - intros x Hx. apply n_half_graph_iff. reflexivity.
Qed.

Theorem halving_trace_field width n a i :
  a < field_base width -> (i <= n)%nat ->
  field_at width (halving_trace width n a) i = halve_steps (n - i) a.
Proof.
  intros Hw Hi. unfold halving_trace. rewrite <- iterate_halving.
  apply packed_trace_field with (B := a); try lia.
  intros x Hx. pose proof (halving_decreases x). lia.
Qed.

Theorem halving_trace_current width n a :
  a < field_base width ->
  field_at width (halving_trace width n a) 0 = halve_steps n a.
Proof.
  intro Hw. rewrite halving_trace_field by auto with arith. now rewrite Nat.sub_0_r.
Qed.

Theorem halving_trace_bound width n a :
  a < field_base width -> halving_trace width n a < pow2 (width * S n).
Proof. intro Hw. exact (bounded_trace_capacity (@halving_trace_correct width n a Hw)). Qed.

Theorem halving_trace_word_correct bs n :
  bounded_trace n_half_graph (word_code bs) (S (length bs)) n (word_code bs)
    (halving_trace (S (length bs)) n (word_code bs)).
Proof. apply halving_trace_correct. exact (proj2 (word_code_bounds_N bs)). Qed.

Theorem halving_trace_word_sentinel bs :
  field_at (S (length bs))
    (halving_trace (S (length bs)) (length bs) (word_code bs)) 0 = 1.
Proof.
  rewrite halving_trace_current by exact (proj2 (word_code_bounds_N bs)).
  apply word_sentinel.
Qed.

Theorem halving_trace_word_past_sentinel bs k :
  field_at (S (length bs))
    (halving_trace (S (length bs)) (S (length bs) + k) (word_code bs)) 0 = 0.
Proof.
  rewrite halving_trace_current by exact (proj2 (word_code_bounds_N bs)).
  apply halve_past_sentinel.
Qed.

Theorem halving_trace_unique width n a left right :
  bounded_trace n_half_graph a width n a left ->
  bounded_trace n_half_graph a width n a right -> left = right.
Proof.
  intros Hl Hr. apply (@bounded_trace_function_unique N.div2 a width n a).
  - destruct Hl as [Hcap [Hinit [Hbound Hsteps]]].
    repeat split; auto. intros i Hi. now apply n_half_graph_iff, Hsteps.
  - destruct Hr as [Hcap [Hinit [Hbound Hsteps]]].
    repeat split; auto. intros i Hi. now apply n_half_graph_iff, Hsteps.
Qed.

Print Assumptions trace_states_nth.
Print Assumptions packed_trace_bound.
Print Assumptions packed_trace_correct.
Print Assumptions bounded_trace_exists.
Print Assumptions bounded_trace_function_unique.
Print Assumptions bounded_trace_deterministic_unique.
Print Assumptions halving_trace_correct.
Print Assumptions halving_trace_word_sentinel.
Print Assumptions halving_trace_unique.
