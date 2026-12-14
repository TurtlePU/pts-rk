(** Ascending ordinal lookup in a supplied descending packed trace.
    The offset is bounded by the trace length in the actual Delta0 formula.
    Indices and witnesses belong to the original, possibly nonstandard, EA
    model; lookup does not decode them as external natural numbers. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EARelationalRecurrences
  EANativeModelLaws EANativeOrder EANativeAddition EANativeDivision
  EANativeCodingAlgebra EANativeCodingSyntax EANativeEvalTactics
  EANativeFieldSemantics EANativeFields EANativeRecoding
  EAAckermannComprehensionAlgebra EAAckermannOrdinalSemantics
  EAAckermannOrdinalTrace EAAckermannOrdinalSuffix EAAckermannOrdinalUniqueness
  EAAckermannOrdinalAdditionSyntax.
Unset Implicit Arguments.

Definition eol_lookup M c w n i a := exists j,
  er_addition M j i n /\ ean_field M c w j a.
Definition eol_lookup_formula c w n i a := bounded_exists n
  (And (Eq (add (Var 0) (ren_term S i)) (ren_term S n))
    (field_formula (ren_term S c) (ren_term S w) (Var 0) (ren_term S a))).
Definition eol_lookup_template := eol_lookup_formula (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).

Lemma eol_lookup_bounded c w n i a : bounded (eol_lookup_formula c w n i a).
Proof. apply bounded_exists_bounded, arithmetic_bounded_and; [apply B_Eq|apply field_formula_bounded]. Qed.
Lemma eol_lookup_language c w n i a : term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA i = true -> term_wf TEA a = true ->
  formula_wf TEA (eol_lookup_formula c w n i a) = true.
Proof.
  intros Hc Hw Hn Hi Ha. apply bounded_exists_language; [exact Hn|].
  unfold And. cbn [formula_wf]. apply andb_true_iff; split.
  - cbn [formula_wf term_wf add]. rewrite !term_wf_ren, Hi, Hn. reflexivity.
  - apply field_formula_language; cbn; rewrite ?term_wf_ren; auto.
Qed.
Lemma eol_lookup_scoped k c w n i a : scoped_term k c = true -> scoped_term k w = true ->
  scoped_term k n = true -> scoped_term k i = true -> scoped_term k a = true ->
  scoped k (eol_lookup_formula c w n i a) = true.
Proof.
  intros Hc Hw Hn Hi Ha. apply bounded_exists_scoped; [exact Hn|].
  unfold And. cbn [scoped]. apply andb_true_iff; split.
  - cbn [scoped scoped_term add]. rewrite !arithmetic_scoped_lift, Hi, Hn. reflexivity.
  - apply field_formula_scoped; cbn; rewrite ?arithmetic_scoped_lift; auto.
Qed.
Lemma eol_lookup_delta0 c w n i a : term_wf TEA c = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA i = true -> term_wf TEA a = true ->
  delta0b TEA (eol_lookup_formula c w n i a) = true.
Proof.
  intros Hc Hw Hn Hi Ha. apply delta0b_correct. split;
    [now apply eol_lookup_language|apply eol_lookup_bounded].
Qed.
Lemma eol_lookup_template_delta0 : delta0b TEA eol_lookup_template = true.
Proof. apply eol_lookup_delta0; reflexivity. Qed.
Lemma eol_lookup_template_scoped : scoped 5 eol_lookup_template = true.
Proof. apply eol_lookup_scoped; reflexivity. Qed.

Section Lookup.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eol_lookup_denote rho tc tw tn ti ta c w n i a :
  er_term_denote M rho tc c -> er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho ti i -> er_term_denote M rho ta a ->
  (er_formula_denote M rho (eol_lookup_formula tc tw tn ti ta) <-> eol_lookup M c w n i a).
Proof.
  intros Hc Hw Hn Hi Ha. unfold eol_lookup_formula.
  rewrite (enc_bounded_exists_denote M classic A rho tn _ n Hn).
  assert (E : forall j, er_formula_denote M (er_extend M j rho)
      (And (Eq (add (Var 0) (ren_term S ti)) (ren_term S tn))
        (field_formula (ren_term S tc) (ren_term S tw) (Var 0) (ren_term S ta))) <->
      er_addition M j i n /\ ean_field M c w j a).
  { intro j. rewrite (er_and_denote M classic),
      (ean_field_denote M classic A (er_extend M j rho)
        (ren_term S tc) (ren_term S tw) (Var 0) (ren_term S ta) c w j a
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
    assert (F : er_formula_denote M (er_extend M j rho)
        (Eq (add (Var 0) (ren_term S ti)) (ren_term S tn)) <-> er_addition M j i n).
    { split.
      - intro H. apply (proj1 (erv_binary M A (er_extend M j rho) 0 (Var 0) (ren_term S ti)
          j i n ltac:(enc_eval A) ltac:(enc_eval A))).
        apply (proj2 (er_equal_term_evaluations M A (er_extend M j rho)
          (add (Var 0) (ren_term S ti)) (ren_term S tn) H n)). enc_eval A.
      - intro H. apply (er_eq_same_value M A (er_extend M j rho)
          (add (Var 0) (ren_term S ti)) (ren_term S tn) n); [|enc_eval A].
        exact (er_fn2_eval M (er_extend M j rho) 0 (Var 0) (ren_term S ti) j i n
          ltac:(enc_eval A) ltac:(enc_eval A) H). }
    now rewrite F. }
  setoid_rewrite E. unfold eol_lookup. split.
  - intros [j [_ H]]. now exists j.
  - intros [j [Hsum Hfield]]. exists j. split;
      [exact (ean_add_lower_left M classic HM j i n Hsum)|auto].
Qed.

Theorem eol_lookup_proper c c' w w' n n' i i' a a' :
  er_equality M c c' -> er_equality M w w' -> er_equality M n n' ->
  er_equality M i i' -> er_equality M a a' ->
  (eol_lookup M c w n i a <-> eol_lookup M c' w' n' i' a').
Proof.
  intros Ec Ew En Ei Ea. unfold eol_lookup. split; intros [j [Hsum Hfield]]; exists j; split.
  - exact (proj1 (er_binary_proper M A 0 j j i i' n n' (er_eq_refl M A j) Ei En) Hsum).
  - exact (proj1 (ean_field_proper M classic A c c' w w' j j a a' Ec Ew (er_eq_refl M A j) Ea) Hfield).
  - exact (proj2 (er_binary_proper M A 0 j j i i' n n' (er_eq_refl M A j) Ei En) Hsum).
  - exact (proj2 (ean_field_proper M classic A c c' w w' j j a a' Ec Ew (er_eq_refl M A j) Ea) Hfield).
Qed.

Theorem eol_lookup_total c w n i : er_order M i n -> exists a, eol_lookup M c w n i a.
Proof.
  intro Hi. destruct (ean_add_interval M classic HM i n Hi) as [j Hsum].
  destruct (ean_field_total M classic HM c w j) as [a [_ Hfield]]. exists a,j. split;
    [exact (ean_add_commutative M classic HM i j n Hsum)|exact Hfield].
Qed.

Theorem eol_lookup_unique c w n i a b : eol_lookup M c w n i a -> eol_lookup M c w n i b ->
  er_equality M a b.
Proof.
  intros [j [Hj Ha]] [k [Hk Hb]].
  apply (ean_field_unique M classic HM c w k a b); [|exact Hb].
  exact (enc_field_index M classic HM c w j k a
    (ean_add_cancel_right M classic HM j k i n n Hj Hk (er_eq_refl M A n)) Ha).
Qed.

Theorem eol_lookup_bounds c w n i a : eol_lookup M c w n i a -> er_order M i n /\ er_order M a c.
Proof.
  intros [j [Hsum Hfield]]. split;
    [exact (ean_add_lower_right M classic HM j i n Hsum)|exact (ean_field_bound M classic HM c w j a Hfield)].
Qed.

Theorem eol_lookup_ordinal c w n B i a : eao_trace M c w n B ->
  eol_lookup M c w n i a -> eao_ordinal M i a.
Proof.
  intros Htrace [j [Hsum Hfield]]. destruct (er_zero_total M A) as [z Hz].
  exact (eao_trace_suffix M classic HM c w n B z j i a Hz Htrace Hsum Hfield).
Qed.

Theorem eol_lookup_exact c w n B i a : eao_trace M c w n B -> er_order M i n ->
  (eol_lookup M c w n i a <-> eao_ordinal M i a).
Proof.
  intros Htrace Hi. split; [exact (eol_lookup_ordinal c w n B i a Htrace)|].
  intro Ha. destruct (eol_lookup_total c w n i Hi) as [b Hb].
  exact (proj1 (eol_lookup_proper c c w w n n i i b a
    (er_eq_refl M A c) (er_eq_refl M A w) (er_eq_refl M A n) (er_eq_refl M A i)
    (eao_ordinal_unique M classic HM i b a (eol_lookup_ordinal c w n B i b Htrace Hb) Ha)) Hb).
Qed.

Theorem eol_lookup_bound c w n B i a : eao_trace M c w n B -> eol_lookup M c w n i a -> er_order M a B.
Proof.
  intros (z & sn & Hz & Hsn & Hseq & Hlast & Hhead & Hedges) [j [Hsum Hfield]].
  exact (eao_edges_field_bound M classic HM c w n B z Hz Hlast Hedges j a
    (ean_add_lower_left M classic HM j i n Hsum) Hfield).
Qed.

Theorem eol_lookup_below_head c w n B z head D i a : er_zero M z -> eao_trace M c w n B ->
  ean_field M c w z head -> ~er_order M D head -> eol_lookup M c w n i a -> ~er_order M D a.
Proof.
  intros Hz Htrace Hhead HD [j [Hsum Hfield]].
  exact (eao_trace_below_head M classic HM c w n B z head D j a Hz Htrace Hhead HD
    (ean_add_lower_left M classic HM j i n Hsum) Hfield).
Qed.

Theorem eol_lookup_head c w n z a : er_zero M z ->
  (eol_lookup M c w n n a <-> ean_field M c w z a).
Proof.
  intro Hz. pose proof (proj2 (eaa_add_zero_left M classic HM z n n Hz) (er_eq_refl M A n)) as Hzn.
  split.
  - intros [j [Hsum Hfield]]. exact (enc_field_index M classic HM c w j z a
      (ean_add_cancel_right M classic HM j z n n n Hsum Hzn (er_eq_refl M A n)) Hfield).
  - intro Hfield. exists z. auto.
Qed.

Theorem eol_lookup_zero_field c w n z a : er_zero M z ->
  (eol_lookup M c w n z a <-> ean_field M c w n a).
Proof.
  intro Hz. split.
  - intros [j [Hsum Hfield]]. exact (enc_field_index M classic HM c w j n a
      (er_eq_sym M A n j (proj1 (er_add_zero_iff M A (ean_model_base_laws M classic HM) j z n Hz) Hsum)) Hfield).
  - intro Hfield. exists n. split; [|exact Hfield].
    exact (proj2 (er_add_zero_iff M A (ean_model_base_laws M classic HM) n z n Hz) (er_eq_refl M A n)).
Qed.

Theorem eol_lookup_zero c w n B i a : eao_trace M c w n B -> er_zero M i ->
  eol_lookup M c w n i a -> er_zero M a.
Proof.
  intros Htrace Hi H. exact (eao_ordinal_zero M classic HM i a Hi (eol_lookup_ordinal c w n B i a Htrace H)).
Qed.

End Lookup.
Print Assumptions eol_lookup_template_delta0.
Print Assumptions eol_lookup_denote.
Print Assumptions eol_lookup_total.
Print Assumptions eol_lookup_exact.
Print Assumptions eol_lookup_unique.
Print Assumptions eol_lookup_below_head.
Print Assumptions eol_lookup_head.
Print Assumptions eol_lookup_zero.
