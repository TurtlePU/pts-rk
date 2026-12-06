(** Arithmetic access to the frozen leading-one binary word code.

    This module is a metatheoretic bridge: it proves relationships between
    executable binary-N operations and BinaryCodec's exact word encoding.
    It does not assert that these computations already have EA graph formulas.

    The auxiliary fixed-width sequence format is least-significant-field
    first and carries its width and length externally. It does not change
    version-one proof packets. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import BinaryCodec.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Definition bit_value (b : bool) : N := if b then 1 else 0.
Definition word_code (bs : list bool) : N := Npos (bits_code bs).
Definition pow2 (n : nat) : N := 2 ^ N.of_nat n.

Theorem word_code_snoc bs b :
  word_code (bs ++ [b]) = 2 * word_code bs + bit_value b.
Proof. unfold word_code. rewrite bits_code_snoc. destruct b; reflexivity. Qed.

Theorem halve_word_snoc bs b :
  N.div2 (word_code (bs ++ [b])) = word_code bs.
Proof. unfold word_code. rewrite bits_code_snoc. destruct b; reflexivity. Qed.

Theorem lowbit_word_snoc bs b :
  N.odd (word_code (bs ++ [b])) = b.
Proof. unfold word_code. rewrite bits_code_snoc. destruct b; reflexivity. Qed.

Theorem remainder_word_snoc bs b :
  word_code (bs ++ [b]) mod 2 = bit_value b.
Proof.
  symmetry. apply N.mod_unique with (q := word_code bs).
  - destruct b; cbn; lia.
  - rewrite word_code_snoc. ring.
Qed.

Fixpoint halve_steps (n : nat) (c : N) : N :=
  match n with O => c | S k => halve_steps k (N.div2 c) end.

Definition bit_at (c : N) (i : nat) : bool := N.odd (halve_steps i c).

Lemma halve_steps_add n m c :
  halve_steps (n + m) c = halve_steps m (halve_steps n c).
Proof. revert c. induction n; intro c; cbn [halve_steps Nat.add]; auto. Qed.

Lemma halve_steps_zero n : halve_steps n 0 = 0.
Proof. induction n; cbn [halve_steps]; auto. Qed.

Theorem halve_steps_suffix prefix suffix :
  halve_steps (length suffix) (word_code (prefix ++ suffix)) = word_code prefix.
Proof.
  induction suffix using rev_ind.
  - cbn. now rewrite app_nil_r.
  - rewrite length_app. cbn [length]. rewrite Nat.add_1_r.
    rewrite app_assoc. cbn [halve_steps].
    rewrite halve_word_snoc. exact IHsuffix.
Qed.

Theorem halve_steps_div_pow2 n c :
  halve_steps n c = c / pow2 n.
Proof.
  revert c. induction n as [|n IH]; intro c.
  - unfold pow2. cbn [halve_steps N.of_nat N.pow]. now rewrite N.div_1_r.
  - cbn [halve_steps]. rewrite IH, N.div2_div.
    unfold pow2. rewrite Nat2N.inj_succ, N.pow_succ_r'.
    rewrite N.Div0.div_div. reflexivity.
Qed.

Theorem halve_steps_shiftr n c :
  halve_steps n c = N.shiftr c (N.of_nat n).
Proof. rewrite N.shiftr_div_pow2. apply halve_steps_div_pow2. Qed.

Theorem bit_at_word_position prefix b suffix :
  bit_at (word_code (prefix ++ [b] ++ suffix)) (length suffix) = b.
Proof.
  unfold bit_at. rewrite app_assoc, halve_steps_suffix.
  apply lowbit_word_snoc.
Qed.

Theorem word_sentinel bs :
  halve_steps (length bs) (word_code bs) = 1.
Proof. exact (halve_steps_suffix [] bs). Qed.

Theorem bit_at_sentinel bs : bit_at (word_code bs) (length bs) = true.
Proof. unfold bit_at. rewrite word_sentinel. reflexivity. Qed.

Theorem halve_past_sentinel bs k :
  halve_steps (S (length bs) + k) (word_code bs) = 0.
Proof.
  replace (S (length bs) + k)%nat with (length bs + S k)%nat by lia.
  rewrite halve_steps_add, word_sentinel.
  cbn [halve_steps]. apply halve_steps_zero.
Qed.

Theorem bit_at_past_sentinel bs k :
  bit_at (word_code bs) (S (length bs) + k) = false.
Proof. unfold bit_at. rewrite halve_past_sentinel. reflexivity. Qed.

Theorem bit_at_testbit c i : bit_at c i = N.testbit c (N.of_nat i).
Proof.
  unfold bit_at. revert c. induction i as [|i IH]; intro c.
  - cbn [halve_steps N.of_nat]. destruct c as [|p]; [reflexivity|].
    destruct p; reflexivity.
  - cbn [halve_steps]. rewrite Nat2N.inj_succ, N.testbit_succ_r_div2 by lia.
    apply IH.
Qed.

Theorem word_code_bounds_N bs :
  pow2 (length bs) <= word_code bs < pow2 (S (length bs)).
Proof.
  pose proof (bits_code_bounds bs) as H.
  unfold word_code, pow2.
  split.
  - rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff.
    rewrite N2Nat.inj_pow, Nat2N.id. exact (proj1 H).
  - rewrite <- N.compare_lt_iff, N2Nat.inj_compare, Nat.compare_lt_iff.
    rewrite N2Nat.inj_pow, Nat2N.id. exact (proj2 H).
Qed.

(** Quotients and fixed-width digit sequences.  The code is zero for the
    empty sequence; the external length distinguishes trailing zero fields. *)
Fixpoint quotient_steps (base : N) (n : nat) (c : N) : N :=
  match n with O => c | S k => quotient_steps base k (c / base) end.

Lemma quotient_steps_zero base n :
  base <> 0 -> quotient_steps base n 0 = 0.
Proof.
  intro Hb. induction n; cbn [quotient_steps]; [reflexivity|].
  rewrite N.Div0.div_0_l. exact IHn.
Qed.

Theorem quotient_steps_div_pow base n c :
  base <> 0 -> quotient_steps base n c = c / base ^ N.of_nat n.
Proof.
  intro Hb. revert c. induction n as [|n IH]; intro c.
  - cbn [quotient_steps N.of_nat N.pow]. now rewrite N.div_1_r.
  - cbn [quotient_steps]. rewrite IH.
    rewrite Nat2N.inj_succ, N.pow_succ_r'.
    rewrite N.Div0.div_div. reflexivity.
Qed.

Theorem halve_steps_quotient_steps n c :
  halve_steps n c = quotient_steps 2 n c.
Proof.
  rewrite halve_steps_div_pow2, quotient_steps_div_pow by discriminate.
  reflexivity.
Qed.

Fixpoint pack_digits (base : N) (digits : list N) : N :=
  match digits with [] => 0 | d :: rest => d + base * pack_digits base rest end.

Definition digits_bounded (base : N) (digits : list N) : Prop :=
  Forall (fun d => d < base) digits.

Definition sequence_entry (base c : N) (i : nat) : N :=
  quotient_steps base i c mod base.

Lemma pack_digits_div base d rest :
  d < base -> pack_digits base (d :: rest) / base = pack_digits base rest.
Proof.
  intro Hd. symmetry. apply N.div_unique with (r := d); [exact Hd|].
  cbn [pack_digits]. ring.
Qed.

Lemma pack_digits_mod base d rest :
  d < base -> pack_digits base (d :: rest) mod base = d.
Proof.
  intro Hd. symmetry. apply N.mod_unique with (q := pack_digits base rest); [exact Hd|].
  cbn [pack_digits]. ring.
Qed.

Theorem pack_digits_bound base digits :
  base <> 0 -> digits_bounded base digits ->
  pack_digits base digits < base ^ N.of_nat (length digits).
Proof.
  intros Hb Hd. induction Hd as [|d rest Hd Hrest IH].
  - cbn. lia.
  - cbn [pack_digits length]. rewrite Nat2N.inj_succ, N.pow_succ_r'. nia.
Qed.

Theorem quotient_steps_pack base digits i :
  base <> 0 -> digits_bounded base digits ->
  quotient_steps base i (pack_digits base digits) =
  pack_digits base (skipn i digits).
Proof.
  intros Hb Hd. revert i. induction Hd as [|d rest Hd Hrest IH]; intros [|i].
  - reflexivity.
  - cbn [pack_digits skipn]. apply quotient_steps_zero; exact Hb.
  - reflexivity.
  - cbn [quotient_steps skipn]. rewrite pack_digits_div by exact Hd. apply IH.
Qed.

Theorem sequence_entry_pack base digits i :
  base <> 0 -> digits_bounded base digits ->
  sequence_entry base (pack_digits base digits) i = nth i digits 0.
Proof.
  intros Hb Hd. revert i. induction Hd as [|d rest Hd Hrest IH]; intros [|i].
  - unfold sequence_entry. cbn [pack_digits quotient_steps nth].
    now rewrite N.Div0.mod_0_l.
  - unfold sequence_entry. cbn [pack_digits nth].
    rewrite quotient_steps_zero by exact Hb. now rewrite N.Div0.mod_0_l.
  - unfold sequence_entry. cbn [quotient_steps nth].
    apply pack_digits_mod. exact Hd.
  - unfold sequence_entry in *. cbn [quotient_steps nth].
    rewrite pack_digits_div by exact Hd. apply IH.
Qed.

Theorem sequence_entry_arithmetic base c i :
  base <> 0 -> sequence_entry base c i = (c / base ^ N.of_nat i) mod base.
Proof. intro Hb. unfold sequence_entry. now rewrite quotient_steps_div_pow. Qed.

Theorem sequence_entry_bound base c i :
  base <> 0 -> sequence_entry base c i < base.
Proof. intro Hb. unfold sequence_entry. now apply N.mod_lt. Qed.

Fixpoint unpack_digits (base : N) (count : nat) (c : N) : list N :=
  match count with
  | O => []
  | S k => c mod base :: unpack_digits base k (c / base)
  end.

Theorem unpack_digits_length base count c :
  length (unpack_digits base count c) = count.
Proof. revert c. induction count; intro c; cbn [unpack_digits length]; auto. Qed.

Theorem unpack_digits_bounded base count c :
  base <> 0 -> digits_bounded base (unpack_digits base count c).
Proof.
  intro Hb. revert c. induction count; intro c; cbn [unpack_digits].
  - constructor.
  - constructor; [now apply N.mod_lt|apply IHcount].
Qed.

Theorem unpack_pack_digits base digits :
  digits_bounded base digits ->
  unpack_digits base (length digits) (pack_digits base digits) = digits.
Proof.
  intro Hd. induction Hd as [|d rest Hd Hrest IH]; [reflexivity|].
  cbn [length unpack_digits].
  rewrite pack_digits_div, pack_digits_mod by exact Hd. now rewrite IH.
Qed.

Theorem pack_unpack_digits base count c :
  pack_digits base (unpack_digits base count c) = c mod base ^ N.of_nat count.
Proof.
  revert c. induction count as [|count IH]; intro c.
  - cbn [pack_digits unpack_digits N.of_nat N.pow]. now rewrite N.mod_1_r.
  - cbn [pack_digits unpack_digits]. rewrite IH.
    rewrite Nat2N.inj_succ, N.pow_succ_r', N.Div0.mod_mul_r. reflexivity.
Qed.

Theorem pack_unpack_digits_bounded base count c :
  c < base ^ N.of_nat count ->
  pack_digits base (unpack_digits base count c) = c.
Proof. intro Hc. rewrite pack_unpack_digits. now apply N.mod_small. Qed.

Theorem pack_digits_injective base left right :
  digits_bounded base left -> digits_bounded base right ->
  length left = length right ->
  pack_digits base left = pack_digits base right -> left = right.
Proof.
  intros Hl Hr Hlen Hcode.
  rewrite <- (unpack_pack_digits Hl), <- (unpack_pack_digits Hr).
  now rewrite Hlen, Hcode.
Qed.

Theorem bit_values_bounded bs : digits_bounded 2 (map bit_value bs).
Proof.
  induction bs as [|b bs IH]; cbn [map]; constructor; [destruct b; cbn; lia|exact IH].
Qed.

Theorem word_code_payload bs :
  word_code bs = pow2 (length bs) + pack_digits 2 (map bit_value (rev bs)).
Proof.
  induction bs using rev_ind.
  - reflexivity.
  - rewrite word_code_snoc, length_app, rev_app_distr.
    cbn [length rev app map pack_digits]. rewrite Nat.add_1_r, IHbs.
    unfold pow2. rewrite Nat2N.inj_succ, N.pow_succ_r'. ring.
Qed.

Theorem word_payload_recovery bs :
  word_code bs mod pow2 (length bs) = pack_digits 2 (map bit_value (rev bs)).
Proof.
  symmetry. apply N.mod_unique with (q := 1).
  - pose proof (pack_digits_bound (base := 2) ltac:(discriminate)
                  (bit_values_bounded (rev bs))) as H.
    rewrite length_map, length_rev in H. exact H.
  - rewrite word_code_payload. ring.
Qed.

Definition field_base (width : nat) : N := pow2 width.
Definition pack_fields (width : nat) (digits : list N) : N :=
  pack_digits (field_base width) digits.
Definition field_at (width : nat) (c : N) (i : nat) : N :=
  sequence_entry (field_base width) c i.
Definition unpack_fields (width count : nat) (c : N) : list N :=
  unpack_digits (field_base width) count c.

Lemma field_base_nonzero width : field_base width <> 0.
Proof. unfold field_base, pow2. apply N.pow_nonzero. discriminate. Qed.

Theorem field_at_pack width digits i :
  digits_bounded (field_base width) digits ->
  field_at width (pack_fields width digits) i = nth i digits 0.
Proof.
  intro Hd. apply sequence_entry_pack; [apply field_base_nonzero|exact Hd].
Qed.

Theorem pack_fields_bound width digits :
  digits_bounded (field_base width) digits ->
  pack_fields width digits < pow2 (width * length digits).
Proof.
  intro Hd. unfold pack_fields.
  pose proof (pack_digits_bound (field_base_nonzero width) Hd) as H.
  unfold field_base, pow2 in *. rewrite Nat2N.inj_mul, N.pow_mul_r.
  exact H.
Qed.

Theorem field_at_arithmetic width c i :
  field_at width c i = (c / pow2 (width * i)) mod pow2 width.
Proof.
  unfold field_at. rewrite sequence_entry_arithmetic by apply field_base_nonzero.
  unfold field_base, pow2. rewrite Nat2N.inj_mul, N.pow_mul_r. reflexivity.
Qed.

Theorem unpack_pack_fields width digits :
  digits_bounded (field_base width) digits ->
  unpack_fields width (length digits) (pack_fields width digits) = digits.
Proof. apply unpack_pack_digits. Qed.

Theorem pack_unpack_fields width count c :
  c < pow2 (width * count) ->
  pack_fields width (unpack_fields width count c) = c.
Proof.
  intro Hc. apply pack_unpack_digits_bounded.
  unfold field_base, pow2 in *. now rewrite Nat2N.inj_mul, N.pow_mul_r in Hc.
Qed.

Theorem unpack_fields_bounded width count c :
  digits_bounded (field_base width) (unpack_fields width count c).
Proof. apply unpack_digits_bounded. apply field_base_nonzero. Qed.

Theorem field_at_bound width c i : field_at width c i < field_base width.
Proof. apply sequence_entry_bound. apply field_base_nonzero. Qed.

(** Standard-N meaning of the explicit arithmetic graph formulas. These
    results relate the executable operations to the formulas; they are not
    substitutions for proofs of these formulas inside the object theory EA. *)
Definition n_quot_graph (c d q : N) : Prop :=
  q * d <= c /\ ~ N.succ q * d <= c.
Definition n_rem_graph (c d r : N) : Prop :=
  ~ d <= r /\ exists q, q <= c /\ c = q * d + r.
Definition n_half_graph (c q : N) : Prop :=
  c = q + q \/ c = N.succ (q + q).

Theorem n_div_quot_graph c d :
  d <> 0 -> n_quot_graph c d (c / d).
Proof.
  intro Hd. pose proof (N.div_mod c d Hd) as E.
  pose proof (N.mod_lt c d Hd) as H.
  unfold n_quot_graph.
  remember (c / d) as q in E |- *.
  remember (c mod d) as r in E,H.
  split; nia.
Qed.

Theorem n_quot_graph_iff c d q :
  d <> 0 -> (n_quot_graph c d q <-> q = c / d).
Proof.
  intro Hd. split.
  - intros [Hlo Hhi]. apply N.div_unique with (r := c - q * d); nia.
  - intro Hq; subst. now apply n_div_quot_graph.
Qed.

Theorem n_quot_graph_bound c d q :
  d <> 0 -> n_quot_graph c d q -> q <= c.
Proof. intros Hd [Hlo Hhi]. nia. Qed.

Theorem n_quot_graph_unique c d q r :
  d <> 0 -> n_quot_graph c d q -> n_quot_graph c d r -> q = r.
Proof.
  intros Hd Hq Hr. apply (@n_quot_graph_iff c d q Hd) in Hq.
  apply (@n_quot_graph_iff c d r Hd) in Hr. congruence.
Qed.

Theorem n_mod_rem_graph c d :
  d <> 0 -> n_rem_graph c d (c mod d).
Proof.
  intro Hd. unfold n_rem_graph. split.
  - pose proof (N.mod_lt c d Hd); lia.
  - exists (c / d). split.
    + apply (@n_quot_graph_bound c d (c / d) Hd). now apply n_div_quot_graph.
    + pose proof (N.div_mod c d Hd). nia.
Qed.

Theorem n_rem_graph_iff c d r :
  d <> 0 -> (n_rem_graph c d r <-> r = c mod d).
Proof.
  intro Hd. split.
  - intros [Hr [q [Hq Hc]]]. apply N.mod_unique with (q := q); nia.
  - intro Hr; subst. now apply n_mod_rem_graph.
Qed.

Theorem n_rem_graph_unique c d r s :
  d <> 0 -> n_rem_graph c d r -> n_rem_graph c d s -> r = s.
Proof.
  intros Hd Hr Hs. apply (@n_rem_graph_iff c d r Hd) in Hr.
  apply (@n_rem_graph_iff c d s Hd) in Hs. congruence.
Qed.

Theorem n_half_graph_quot c q : n_half_graph c q <-> n_quot_graph c 2 q.
Proof. unfold n_half_graph, n_quot_graph. split; [intros [H|H]|intros [Hlo Hhi]]; lia. Qed.

Theorem n_half_graph_iff c q : n_half_graph c q <-> q = N.div2 c.
Proof.
  rewrite n_half_graph_quot, n_quot_graph_iff by discriminate.
  now rewrite N.div2_div.
Qed.

Theorem n_halve_steps_graph c i :
  n_quot_graph c (pow2 i) (halve_steps i c).
Proof.
  rewrite halve_steps_div_pow2. apply n_div_quot_graph.
  exact (field_base_nonzero i).
Qed.

Definition n_field_graph (width : nat) (c : N) (i : nat) (r : N) : Prop :=
  exists q, q <= c /\ n_quot_graph c (pow2 (width * i)) q /\
                         n_rem_graph q (pow2 width) r.

Theorem n_field_graph_iff width c i r :
  n_field_graph width c i r <-> r = field_at width c i.
Proof.
  rewrite field_at_arithmetic. unfold n_field_graph. split.
  - intros [q [Hq [Hquot Hrem]]].
    apply (@n_quot_graph_iff c (pow2 (width * i)) q
             (field_base_nonzero (width * i))) in Hquot.
    apply (@n_rem_graph_iff q (pow2 width) r (field_base_nonzero width)) in Hrem.
    now subst.
  - intro Hr. exists (c / pow2 (width * i)). split.
    + apply (@n_quot_graph_bound c (pow2 (width * i)) (c / pow2 (width * i))
               (field_base_nonzero (width * i))).
      apply n_div_quot_graph. exact (field_base_nonzero (width * i)).
    + split.
      * apply n_div_quot_graph. exact (field_base_nonzero (width * i)).
      * apply (@n_rem_graph_iff (c / pow2 (width * i)) (pow2 width) r
                 (field_base_nonzero width)). exact Hr.
Qed.

Theorem n_field_graph_pack width digits i :
  digits_bounded (field_base width) digits ->
  n_field_graph width (pack_fields width digits) i (nth i digits 0).
Proof. intro Hd. apply n_field_graph_iff. symmetry. now apply field_at_pack. Qed.

Theorem bit_value_odd_mod c : bit_value (N.odd c) = c mod 2.
Proof.
  apply N.mod_unique with (q := N.div2 c).
  - destruct (N.odd c); cbn; lia.
  - pose proof (N.div2_odd c). unfold bit_value.
    destruct (N.odd c); exact H.
Qed.

Theorem bit_at_field c i : bit_value (bit_at c i) = field_at 1 c i.
Proof.
  unfold bit_at. rewrite bit_value_odd_mod, halve_steps_div_pow2.
  rewrite field_at_arithmetic, Nat.mul_1_l. reflexivity.
Qed.

Theorem n_bit_graph_iff c i r :
  n_field_graph 1 c i r <-> r = bit_value (bit_at c i).
Proof. rewrite n_field_graph_iff, bit_at_field. reflexivity. Qed.

Print Assumptions word_code_snoc.
Print Assumptions halve_steps_div_pow2.
Print Assumptions bit_at_word_position.
Print Assumptions bit_at_testbit.
Print Assumptions word_code_bounds_N.
Print Assumptions quotient_steps_div_pow.
Print Assumptions quotient_steps_pack.
Print Assumptions sequence_entry_pack.
Print Assumptions field_at_pack.
Print Assumptions pack_fields_bound.
Print Assumptions field_at_arithmetic.
Print Assumptions unpack_pack_digits.
Print Assumptions pack_unpack_digits.
Print Assumptions pack_digits_injective.
Print Assumptions word_code_payload.
Print Assumptions word_payload_recovery.
Print Assumptions unpack_pack_fields.
Print Assumptions pack_unpack_fields.
Print Assumptions n_quot_graph_iff.
Print Assumptions n_rem_graph_iff.
Print Assumptions n_half_graph_iff.
Print Assumptions n_halve_steps_graph.
Print Assumptions n_field_graph_iff.
Print Assumptions n_field_graph_pack.
Print Assumptions n_bit_graph_iff.

