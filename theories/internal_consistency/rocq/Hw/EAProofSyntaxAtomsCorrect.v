(** Completeness of the bounded positive-word tableau and the exact Atom
    graph.  Auxiliary arrays are packed with the existing field codec. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1 EAProofSyntaxAtoms.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Lemma eap_word_positive bs : 0 < word_code bs.
Proof. unfold word_code. lia. Qed.
Lemma eap_word_prefix_lower prefix suffix :
  word_code suffix <= word_code (prefix ++ suffix).
Proof.
  pose proof (eap_word_code_append prefix suffix).
  pose proof (eap_word_positive prefix). nia.
Qed.

Definition eap_pos_state p := (Npos p, word_code (pos_bits p)).
Fixpoint eap_pos_states (p : positive) : list (N * N) :=
  eap_pos_state p :: match p with xH => [] | xO q | xI q => eap_pos_states q end.

Lemma eap_pos_states_head p : nth 0 (eap_pos_states p) (0, 0) = eap_pos_state p.
Proof. destruct p; reflexivity. Qed.
Lemma eap_pos_states_length p : length (eap_pos_states p) = positive_digits p.
Proof. induction p; cbn; congruence. Qed.
Lemma eap_pos_states_length_positive p : (0 < length (eap_pos_states p))%nat.
Proof. rewrite eap_pos_states_length. apply positive_digits_positive. Qed.
Lemma eap_pos_states_length_bound p : N.of_nat (length (eap_pos_states p)) <= Npos p.
Proof.
  rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, Nat2N.id.
  rewrite eap_pos_states_length. apply positive_digits_le_value.
Qed.
Lemma eap_pos_states_last p :
  nth (length (eap_pos_states p) - 1) (eap_pos_states p) (0, 0) = (1, 2).
Proof.
  induction p; [| |reflexivity]; cbn [eap_pos_states length].
  all: pose proof (eap_pos_states_length_positive p) as H.
  all: replace (S (length (eap_pos_states p)) - 1)%nat with
    (S (length (eap_pos_states p) - 1))%nat by lia.
  all: cbn [nth]; exact IHp.
Qed.

Lemma eap_pos_states_bound p :
  Forall (fun s => fst s <= Npos p /\ snd s <= word_code (pos_bits p)) (eap_pos_states p).
Proof.
  induction p; cbn [eap_pos_states].
  - constructor; [unfold eap_pos_state; cbn [fst snd]; lia |].
    eapply Forall_impl; [|exact IHp]. intros [n c] [Hn Hc]. cbn [fst snd] in *.
    split; [lia |]. transitivity (word_code (pos_bits p)); [exact Hc |].
    exact (eap_word_prefix_lower [true; true] (pos_bits p)).
  - constructor; [unfold eap_pos_state; cbn [fst snd]; lia |].
    eapply Forall_impl; [|exact IHp]. intros [n c] [Hn Hc]. cbn [fst snd] in *.
    split; [lia |]. transitivity (word_code (pos_bits p)); [exact Hc |].
    exact (eap_word_prefix_lower [true; false] (pos_bits p)).
  - constructor; [split; reflexivity | constructor].
Qed.

Lemma eap_pos_zero_step p :
  eap_pos_step (Npos (xO p)) (word_code (pos_bits (xO p)))
    (Npos p) (word_code (pos_bits p)).
Proof.
  split; [lia |]. left. split; [reflexivity |]. split.
  - unfold word_code. rewrite code_bits_bits_code. reflexivity.
  - unfold word_code. discriminate.
Qed.
Lemma eap_pos_one_step p :
  eap_pos_step (Npos (xI p)) (word_code (pos_bits (xI p)))
    (Npos p) (word_code (pos_bits p)).
Proof.
  split; [lia |]. right. split; [lia |]. split.
  - unfold word_code. rewrite code_bits_bits_code. reflexivity.
  - unfold word_code. discriminate.
Qed.
Lemma eap_pos_states_steps p i : (S i < length (eap_pos_states p))%nat ->
  eap_pos_step
    (fst (nth i (eap_pos_states p) (0, 0))) (snd (nth i (eap_pos_states p) (0, 0)))
    (fst (nth (S i) (eap_pos_states p) (0, 0))) (snd (nth (S i) (eap_pos_states p) (0, 0))).
Proof.
  revert i. induction p; intros [|i] Hi; cbn [eap_pos_states length nth] in *.
  - rewrite eap_pos_states_head. apply eap_pos_one_step.
  - apply IHp. lia.
  - rewrite eap_pos_states_head. apply eap_pos_zero_step.
  - apply IHp. lia.
  - lia.
  - lia.
Qed.

Lemma eap_pos_array_digits p :
  let w := N.to_nat (N.succ (Npos p + word_code (pos_bits p))) in
  digits_bounded (field_base w) (map fst (eap_pos_states p)) /\
  digits_bounded (field_base w) (map snd (eap_pos_states p)).
Proof.
  intros w. assert (Hb : Npos p + word_code (pos_bits p) < field_base w).
  { unfold w, field_base, pow2. rewrite N2Nat.id.
    pose proof (eap_pow_exponent_bound (N.succ (Npos p + word_code (pos_bits p)))). lia. }
  pose proof (eap_pos_states_bound p) as H. unfold digits_bounded.
  split; apply Forall_map; eapply Forall_impl; [|exact H| |exact H]; intros [n c] [Hn Hc]; cbn [fst snd] in *; try lia.
Qed.

Lemma eap_pos_array_capacity p (pick : N * N -> N) :
  let w := N.to_nat (N.succ (Npos p + word_code (pos_bits p))) in
  digits_bounded (field_base w) (map pick (eap_pos_states p)) ->
  pack_fields w (map pick (eap_pos_states p)) <=
    2 ^ ((Npos p + word_code (pos_bits p) + 1) * N.succ (Npos p)).
Proof.
  intros w Hd. pose proof (@pack_fields_bound w (map pick (eap_pos_states p)) Hd) as Hpack.
  unfold pow2 in Hpack. rewrite Nat2N.inj_mul, length_map in Hpack.
  unfold w in Hpack. rewrite N2Nat.id in Hpack.
  pose proof (eap_pos_states_length_bound p) as Hlen.
  assert (Hpow :
    2 ^ (N.succ (Npos p + word_code (pos_bits p)) * N.of_nat (length (eap_pos_states p))) <=
    2 ^ ((Npos p + word_code (pos_bits p) + 1) * N.succ (Npos p))).
  { apply N.pow_le_mono_r; [discriminate | nia]. }
  unfold w. lia.
Qed.

Theorem eap_pos_bits_complete rho n c :
  eap_pos_valid (term_denote rho n) (term_denote rho c) ->
  formula_denote rho (eap_pos_bits_formula n c).
Proof.
  intros [p [Hn Hc]]. rewrite eap_pos_bits_denote, Hn, Hc.
  set (xs := eap_pos_states p).
  set (w := N.to_nat (N.succ (Npos p + word_code (pos_bits p)))).
  set (k := (length xs - 1)%nat).
  destruct (eap_pos_array_digits p) as [HA HC].
  exists (N.of_nat k), (pack_fields w (map fst xs)), (pack_fields w (map snd xs)).
  split.
  - rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff, Nat2N.id.
    unfold k, xs. rewrite eap_pos_states_length.
    pose proof (positive_digits_le_value p). lia.
  - split; [apply eap_pos_array_capacity, HA |].
    split; [apply eap_pos_array_capacity, HC |]. rewrite Nat2N.id.
    unfold eap_pos_trace.
    assert (HF : forall i, field_at w (pack_fields w (map fst xs)) i = fst (nth i xs (0, 0))).
    { intro i. rewrite field_at_pack by exact HA. exact (map_nth fst xs (0, 0) i). }
    assert (HG : forall i, field_at w (pack_fields w (map snd xs)) i = snd (nth i xs (0, 0))).
    { intro i. rewrite field_at_pack by exact HC. exact (map_nth snd xs (0, 0) i). }
    rewrite HF, HG, HF, HG. unfold k, xs. rewrite eap_pos_states_head, eap_pos_states_last.
    cbn [eap_pos_state fst snd]. repeat split; try reflexivity.
    intros i Hi. unfold eap_pos_edge.
    exists (fst (nth i xs (0, 0))), (snd (nth i xs (0, 0))),
      (fst (nth (S i) xs (0, 0))), (snd (nth (S i) xs (0, 0))).
    pose proof (eap_pos_states_bound p) as Hb. rewrite Forall_forall in Hb.
    assert (Hbi := Hb (nth i xs (0, 0)) ltac:(apply nth_In; unfold xs; lia)).
    assert (Hbj := Hb (nth (S i) xs (0, 0)) ltac:(apply nth_In; unfold xs; lia)).
    split; [lia |]. split; [lia |]. split; [lia |]. split; [lia |].
    rewrite HF, HG, HF, HG. do 4 (split; [reflexivity |]).
    apply eap_pos_states_steps. unfold xs in *. lia.
Qed.

Theorem eap_pos_bits_correct rho n c :
  formula_denote rho (eap_pos_bits_formula n c) <->
  exists p, term_denote rho n = Npos p /\ term_denote rho c = word_code (pos_bits p).
Proof. split; [apply eap_pos_bits_sound | apply eap_pos_bits_complete]. Qed.

Lemma eap_atom_code_positive p :
  word_code (tree_bits (Atom (N.to_nat (Npos p)))) =
  word_code ([false; true] ++ pos_bits p).
Proof. cbn [tree_bits]. unfold nat_bits. rewrite N2Nat.id. reflexivity. Qed.

Theorem eap_atom_correct rho n c :
  formula_denote rho (eap_atom_formula n c) <->
  term_denote rho c = word_code (tree_bits (Atom (N.to_nat (term_denote rho n)))).
Proof.
  unfold eap_atom_formula.
  rewrite eap_disjunction_denote by (apply bounded_formula_denote_dec;
    apply arithmetic_bounded_and; constructor).
  rewrite conjunction_denote by (apply equation_denote_dec).
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply eap_pos_bits_bounded | apply eap_concat_bounded]).
  setoid_rewrite conjunction_denote at 1; try
    (apply bounded_formula_denote_dec; first [apply eap_pos_bits_bounded | apply eap_concat_bounded]).
  setoid_rewrite eap_pos_bits_correct.
  cbn [formula_denote term_denote zero extend_valuation].
  repeat setoid_rewrite term_denote_lift. rewrite eap_small_denote.
  split.
  - intros [[Hn Hc] | [d [Hd [[p [Hn Hp]] HC]]]].
    + rewrite Hn. exact Hc.
    + apply (proj1 (@eap_concat_words (extend_valuation d rho) (eap_small 5)
        (Var 0) (ren_term S c) [false; true] (pos_bits p)
        ltac:(reflexivity) Hp)) in HC.
      rewrite term_denote_lift in HC. rewrite Hn, eap_atom_code_positive. exact HC.
  - intro Hc. destruct (term_denote rho n) as [|p] eqn:Hn.
    + left. split; [reflexivity | exact Hc].
    + right. rewrite eap_atom_code_positive in Hc.
      exists (word_code (pos_bits p)). split.
      * rewrite Hc. apply eap_word_prefix_lower.
      * split; [exists p; auto |].
        apply (proj2 (@eap_concat_words (extend_valuation (word_code (pos_bits p)) rho)
          (eap_small 5) (Var 0) (ren_term S c) [false; true] (pos_bits p)
          ltac:(reflexivity) ltac:(reflexivity))).
        now rewrite term_denote_lift.
Qed.

Theorem eap_atom_natural rho n c k : term_denote rho n = N.of_nat k ->
  (formula_denote rho (eap_atom_formula n c) <->
   term_denote rho c = Npos (tree_code (Atom k))).
Proof. intro Hn. rewrite eap_atom_correct, Hn, Nat2N.id. reflexivity. Qed.

Example eap_atom_template_delta0 :
  delta0b TEA (eap_atom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.
Example eap_atom_template_scoped :
  scoped 2 (eap_atom_formula (Var 0) (Var 1)) = true.
Proof. reflexivity. Qed.

Print Assumptions eap_pos_bits_correct.
Print Assumptions eap_atom_correct.
Print Assumptions eap_atom_template_delta0.
Print Assumptions eap_atom_template_scoped.
