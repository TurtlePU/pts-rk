(** Finite Boolean witness tables for bounded syntax diagrams.  The bit
    table is auxiliary arithmetic data, not a change to the packet format. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith Lia.
From Hw Require Import Syntax Theories BinaryCodec BitAccess ArithmeticGraphs
  ArithmeticSemantics TraceFormulas EAProofSyntaxV1.
Import ListNotations.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_selected_formula (table index : term) := bit_formula table index one.

Lemma eap_selected_bounded table index : bounded (eap_selected_formula table index).
Proof. apply bit_formula_bounded. Qed.
Lemma eap_selected_language table index : term_wf TEA table = true ->
  term_wf TEA index = true -> formula_wf TEA (eap_selected_formula table index) = true.
Proof. intros Ht Hi. apply bit_formula_language; auto. Qed.
Lemma eap_selected_scoped k table index : scoped_term k table = true ->
  scoped_term k index = true -> scoped k (eap_selected_formula table index) = true.
Proof. intros Ht Hi. apply bit_formula_scoped; auto. Qed.
Lemma eap_selected_denote rho table index :
  formula_denote rho (eap_selected_formula table index) <->
  bit_at (term_denote rho table) (N.to_nat (term_denote rho index)) = true.
Proof.
  unfold eap_selected_formula. rewrite bit_formula_denote.
  change (1 = bit_value (bit_at (term_denote rho table) (N.to_nat (term_denote rho index))) <->
    bit_at (term_denote rho table) (N.to_nat (term_denote rho index)) = true).
  destruct (bit_at _ _); cbn; split; congruence.
Qed.

Definition eap_table_data (f : nat -> bool) (count : nat) :=
  pack_fields 1 (map bit_value (map f (seq 0 count))).

Lemma eap_table_data_digits f count :
  digits_bounded (field_base 1) (map bit_value (map f (seq 0 count))).
Proof. apply bit_values_bounded. Qed.

Lemma eap_table_data_bound f count : eap_table_data f count < 2 ^ N.of_nat count.
Proof.
  pose proof (@pack_fields_bound 1 (map bit_value (map f (seq 0 count)))
    (eap_table_data_digits f count)) as H.
  rewrite !length_map, length_seq, Nat.mul_1_l in H. exact H.
Qed.

Lemma eap_table_data_access f count i : (i < count)%nat ->
  bit_at (eap_table_data f count) i = f i.
Proof.
  intro Hi. assert (H : bit_value (bit_at (eap_table_data f count) i) = bit_value (f i)).
  { rewrite bit_at_field. unfold eap_table_data. rewrite field_at_pack by apply eap_table_data_digits.
    change (nth i (map bit_value (map f (seq 0 count))) (bit_value false) = bit_value (f i)).
    rewrite map_nth.
    rewrite (@nth_indep bool (map f (seq 0 count)) i false (f 0%nat)) by
      (rewrite length_map, length_seq; exact Hi).
    rewrite map_nth, seq_nth by exact Hi. reflexivity. }
  destruct (bit_at _ _), (f i); cbn in H; congruence.
Qed.

Theorem eap_table_realizes (bound : N) (f : N -> bool) :
  exists table, table < 2 ^ N.succ bound /\
    forall i, i <= bound -> bit_at table (N.to_nat i) = f i.
Proof.
  exists (eap_table_data (fun i => f (N.of_nat i)) (S (N.to_nat bound))). split.
  - pose proof (eap_table_data_bound (fun i => f (N.of_nat i)) (S (N.to_nat bound))) as H.
    now rewrite Nat2N.inj_succ, N2Nat.id in H.
  - intros i Hi. rewrite eap_table_data_access, N2Nat.id; [reflexivity |].
    rewrite <- N.compare_le_iff, N2Nat.inj_compare, Nat.compare_le_iff in Hi. lia.
Qed.

Print Assumptions eap_table_realizes.
