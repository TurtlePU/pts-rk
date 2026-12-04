(** Literal arithmetic primitives for the frozen version-one word format.

    A word has the leading-one sentinel of [BinaryCodec.bits_code].  These
    formulas describe its payload length, concatenation, and the [Fork]
    constructor.  The standard-N correspondence below is with the existing
    encoder; there is no alternative packet encoding or proof checker here.
    The full internal proof predicate additionally needs the typed syntax,
    axiom, substitution, and chronological-line checks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_word_length_formula (c n : term) : formula :=
  And (le (exp2 n) c) (Not (le (exp2 (succ n)) c)).

(** [n] is the number of payload bits of [b].  Concatenation removes b's
    sentinel and retains a's sentinel. *)
Definition eap_append_formula (a b n c : term) : formula :=
  And (Not (Eq a zero))
    (And (eap_word_length_formula b n)
      (Eq (add c (exp2 n)) (add (mul a (exp2 n)) b))).

Definition eap_concat_formula (a b c : term) : formula :=
  bounded_exists b
    (eap_append_formula (ren_term S a) (ren_term S b) (Var 0)
      (ren_term S c)).

(** The tree constructor is the single tag bit [true] followed by its two
    subtrees.  The two existential witnesses are payload lengths, not an
    alternative representation of the children. *)
Definition eap_fork_formula (a b c : term) : formula :=
  bounded_exists a
    (bounded_exists (ren_term S b)
      (And (eap_word_length_formula (ren_term S (ren_term S a)) (Var 1))
        (eap_append_formula
          (add (ren_term S (ren_term S a))
            (mul (succ one) (exp2 (Var 1))))
          (ren_term S (ren_term S b)) (Var 0)
          (ren_term S (ren_term S c))))).

Lemma eap_word_length_bounded c n : bounded (eap_word_length_formula c n).
Proof. apply arithmetic_bounded_and; [apply B_Rel2 | apply B_Not, B_Rel2]. Qed.
Lemma eap_append_bounded a b n c : bounded (eap_append_formula a b n c).
Proof.
  apply arithmetic_bounded_and; [apply B_Not, B_Eq |].
  apply arithmetic_bounded_and; [apply eap_word_length_bounded | apply B_Eq].
Qed.
Lemma eap_concat_bounded a b c : bounded (eap_concat_formula a b c).
Proof. apply bounded_exists_bounded, eap_append_bounded. Qed.
Lemma eap_fork_bounded a b c : bounded (eap_fork_formula a b c).
Proof.
  apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and;
    [apply eap_word_length_bounded | apply eap_append_bounded].
Qed.

Lemma eap_word_length_language c n :
  term_wf TEA c = true -> term_wf TEA n = true ->
  formula_wf TEA (eap_word_length_formula c n) = true.
Proof. intros Hc Hn. unfold eap_word_length_formula, And, le, exp2, succ; cbn.
  now rewrite Hc, Hn. Qed.
Lemma eap_append_language a b n c :
  term_wf TEA a = true -> term_wf TEA b = true ->
  term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_append_formula a b n c) = true.
Proof.
  intros Ha Hb Hn Hc. unfold eap_append_formula, eap_word_length_formula,
    And, le, exp2, succ, zero, add, mul; cbn. now rewrite Ha, Hb, Hn, Hc.
Qed.
Lemma eap_concat_language a b c :
  term_wf TEA a = true -> term_wf TEA b = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_concat_formula a b c) = true.
Proof.
  intros Ha Hb Hc. apply bounded_exists_language; [exact Hb |].
  apply eap_append_language; rewrite ?term_wf_ren; auto.
Qed.
Lemma eap_fork_language a b c :
  term_wf TEA a = true -> term_wf TEA b = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_fork_formula a b c) = true.
Proof.
  intros Ha Hb Hc. apply bounded_exists_language; [exact Ha |].
  apply bounded_exists_language; [now rewrite term_wf_ren |].
  unfold And; cbn [formula_wf].
  rewrite eap_word_length_language by (rewrite ?term_wf_ren; auto).
  rewrite eap_append_language; [reflexivity | | | |];
    unfold add, mul, succ, one, zero, exp2; cbn;
    repeat rewrite term_wf_ren; auto; now rewrite Ha.
Qed.

Lemma eap_word_length_scoped k c n :
  scoped_term k c = true -> scoped_term k n = true ->
  scoped k (eap_word_length_formula c n) = true.
Proof. intros Hc Hn. unfold eap_word_length_formula, And, le, exp2, succ; cbn.
  now rewrite Hc, Hn. Qed.
Lemma eap_append_scoped k a b n c :
  scoped_term k a = true -> scoped_term k b = true ->
  scoped_term k n = true -> scoped_term k c = true ->
  scoped k (eap_append_formula a b n c) = true.
Proof.
  intros Ha Hb Hn Hc. unfold eap_append_formula, eap_word_length_formula,
    And, le, exp2, succ, zero, add, mul; cbn. now rewrite Ha, Hb, Hn, Hc.
Qed.
Lemma eap_concat_scoped k a b c :
  scoped_term k a = true -> scoped_term k b = true -> scoped_term k c = true ->
  scoped k (eap_concat_formula a b c) = true.
Proof.
  intros Ha Hb Hc. apply bounded_exists_scoped; [exact Hb |].
  apply eap_append_scoped; rewrite ?arithmetic_scoped_lift; auto.
Qed.
Lemma eap_fork_scoped k a b c :
  scoped_term k a = true -> scoped_term k b = true -> scoped_term k c = true ->
  scoped k (eap_fork_formula a b c) = true.
Proof.
  intros Ha Hb Hc. apply bounded_exists_scoped; [exact Ha |].
  apply bounded_exists_scoped; [now rewrite arithmetic_scoped_lift |].
  unfold And; cbn [scoped].
  rewrite eap_word_length_scoped by
    (repeat rewrite arithmetic_scoped_lift; cbn; auto).
  rewrite eap_append_scoped; [reflexivity | | | |];
    unfold add, mul, succ, one, zero, exp2; cbn;
    repeat rewrite arithmetic_scoped_lift; auto; now rewrite Ha.
Qed.

Lemma eap_word_length_denote rho c n :
  formula_denote rho (eap_word_length_formula c n) <->
  2 ^ term_denote rho n <= term_denote rho c < 2 ^ N.succ (term_denote rho n).
Proof.
  unfold eap_word_length_formula.
  rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; constructor; constructor).
  cbn [formula_denote term_denote le exp2 succ arithmetic_fn1 Nat.eqb]. lia.
Qed.

Lemma eap_append_denote rho a b n c :
  formula_denote rho (eap_append_formula a b n c) <->
  term_denote rho a <> 0 /\
  (2 ^ term_denote rho n <= term_denote rho b < 2 ^ N.succ (term_denote rho n)) /\
  term_denote rho c + 2 ^ term_denote rho n =
    term_denote rho a * 2 ^ term_denote rho n + term_denote rho b.
Proof.
  unfold eap_append_formula.
  rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; repeat first
      [apply arithmetic_bounded_and | apply eap_word_length_bounded | constructor]).
  rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eap_word_length_bounded | constructor]).
  rewrite eap_word_length_denote. reflexivity.
Qed.

Lemma eap_concat_denote rho a b c :
  formula_denote rho (eap_concat_formula a b c) <->
  exists n, n <= term_denote rho b /\ term_denote rho a <> 0 /\
    (2 ^ n <= term_denote rho b < 2 ^ N.succ n) /\
    term_denote rho c + 2 ^ n = term_denote rho a * 2 ^ n + term_denote rho b.
Proof.
  unfold eap_concat_formula. rewrite bounded_exists_denote by
    (intros; apply bounded_formula_denote_dec, eap_append_bounded).
  setoid_rewrite eap_append_denote.
  setoid_rewrite term_denote_lift. reflexivity.
Qed.

Lemma eap_pow_exponent_bound n : n < 2 ^ n.
Proof.
  pose proof (pow2_ge_succ (N.to_nat n)) as H.
  rewrite <- N.compare_lt_iff, N2Nat.inj_compare, Nat.compare_lt_iff.
  rewrite N2Nat.inj_pow. change (N.to_nat n < 2 ^ N.to_nat n)%nat. lia.
Qed.

Lemma eap_word_length_unique c m n :
  2 ^ m <= c < 2 ^ N.succ m ->
  2 ^ n <= c < 2 ^ N.succ n -> m = n.
Proof.
  intros Hm Hn. destruct (N.lt_trichotomy m n) as [H | [H | H]]; [|exact H|].
  - assert (2 ^ N.succ m <= 2 ^ n).
    { apply N.pow_le_mono_r; lia. } lia.
  - assert (2 ^ N.succ n <= 2 ^ m).
    { apply N.pow_le_mono_r; lia. } lia.
Qed.

Lemma eap_word_length_bound bs : N.of_nat (length bs) <= word_code bs.
Proof.
  pose proof (word_code_bounds_N bs) as H.
  pose proof (eap_pow_exponent_bound (N.of_nat (length bs))). unfold pow2 in H. lia.
Qed.

Lemma eap_word_code_append left right :
  word_code (left ++ right) + pow2 (length right) =
  word_code left * pow2 (length right) + word_code right.
Proof.
  induction right using rev_ind.
  - rewrite app_nil_r. change (word_code left + 1 = word_code left * 1 + 1). ring.
  - rewrite app_assoc, !word_code_snoc, length_app.
    cbn [length]. rewrite Nat.add_1_r. unfold pow2 in *.
    rewrite Nat2N.inj_succ, N.pow_succ_r'. nia.
Qed.

Lemma eap_word_code_cons_true bs :
  word_code (true :: bs) = word_code bs + 2 * pow2 (length bs).
Proof.
  pose proof (eap_word_code_append [true] bs) as H.
  change (word_code (true :: bs) + pow2 (length bs) =
    3 * pow2 (length bs) + word_code bs) in H. lia.
Qed.

Theorem eap_concat_words rho a b c left right :
  term_denote rho a = word_code left -> term_denote rho b = word_code right ->
  (formula_denote rho (eap_concat_formula a b c) <->
   term_denote rho c = word_code (left ++ right)).
Proof.
  intros Ha Hb. rewrite eap_concat_denote, Ha, Hb.
  pose proof (word_code_bounds_N right) as Hlen. unfold pow2 in Hlen.
  rewrite Nat2N.inj_succ in Hlen.
  pose proof (eap_word_code_append left right) as Hcat. unfold pow2 in Hcat.
  split.
  - intros [n [_ [_ [Hn Hc]]]].
    assert (n = N.of_nat (length right)) by
      (eapply eap_word_length_unique; eassumption).
    subst n. lia.
  - intro Hc. exists (N.of_nat (length right)).
    split; [apply eap_word_length_bound |].
    split; [unfold word_code; discriminate |]. split; [exact Hlen | congruence].
Qed.

Lemma eap_fork_denote rho a b c :
  formula_denote rho (eap_fork_formula a b c) <->
  exists na nb, na <= term_denote rho a /\ nb <= term_denote rho b /\
    (2 ^ na <= term_denote rho a < 2 ^ N.succ na) /\
    (2 ^ nb <= term_denote rho b < 2 ^ N.succ nb) /\
    term_denote rho c + 2 ^ nb =
      (term_denote rho a + 2 * 2 ^ na) * 2 ^ nb + term_denote rho b.
Proof.
  unfold eap_fork_formula.
  rewrite bounded_exists_denote by
    (intros; apply bounded_formula_denote_dec, bounded_exists_bounded,
      arithmetic_bounded_and; [apply eap_word_length_bounded | apply eap_append_bounded]).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply eap_word_length_bounded | apply eap_append_bounded]].
  setoid_rewrite conjunction_denote; try
    (apply bounded_formula_denote_dec; first [apply eap_word_length_bounded | apply eap_append_bounded]).
  setoid_rewrite eap_word_length_denote.
  setoid_rewrite eap_append_denote.
  cbn [term_denote arithmetic_fn1 arithmetic_fn2 add mul succ one zero exp2 extend_valuation].
  repeat setoid_rewrite term_denote_lift.
  split.
  - intros [na [Ha [nb [Hb [Hna [Hnz [Hnb Hc]]]]]]].
    exists na, nb. auto.
  - intros [na [nb [Ha [Hb [Hna [Hnb Hc]]]]]].
    exists na. split; [exact Ha |]. exists nb. split; [exact Hb |].
    split; [exact Hna |]. split.
    + pose proof (N.pow_nonzero 2 na ltac:(discriminate)). nia.
    + split; assumption.
Qed.

Theorem eap_fork_trees rho a b c left right :
  term_denote rho a = word_code (tree_bits left) ->
  term_denote rho b = word_code (tree_bits right) ->
  (formula_denote rho (eap_fork_formula a b c) <->
   term_denote rho c = word_code (tree_bits (Fork left right))).
Proof.
  intros Ha Hb. rewrite eap_fork_denote, Ha, Hb.
  pose proof (word_code_bounds_N (tree_bits left)) as Hla.
  pose proof (word_code_bounds_N (tree_bits right)) as Hlb.
  unfold pow2 in Hla, Hlb. rewrite Nat2N.inj_succ in Hla, Hlb.
  pose proof (eap_word_code_append (true :: tree_bits left) (tree_bits right)) as Hcat.
  rewrite eap_word_code_cons_true in Hcat. unfold pow2 in Hcat.
  change (word_code (tree_bits (Fork left right)) + 2 ^ N.of_nat (length (tree_bits right)) =
    (word_code (tree_bits left) + 2 * 2 ^ N.of_nat (length (tree_bits left))) *
      2 ^ N.of_nat (length (tree_bits right)) + word_code (tree_bits right)) in Hcat.
  split.
  - intros [na [nb [_ [_ [Hna [Hnb Hc]]]]]].
    assert (na = N.of_nat (length (tree_bits left))) by
      (eapply eap_word_length_unique; eassumption).
    assert (nb = N.of_nat (length (tree_bits right))) by
      (eapply eap_word_length_unique; eassumption).
    subst na nb. lia.
  - intro Hc. exists (N.of_nat (length (tree_bits left))),
      (N.of_nat (length (tree_bits right))).
    repeat split; try apply eap_word_length_bound; try tauto. congruence.
Qed.

Print Assumptions eap_concat_words.
Print Assumptions eap_fork_trees.
