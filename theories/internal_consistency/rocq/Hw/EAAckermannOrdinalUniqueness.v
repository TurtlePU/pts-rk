(** Uniform uniqueness of ordinal traces at model-valued indices.  The
    synchronized field predicate is an explicit original-EA Delta0 formula,
    so reverse induction remains valid in nonstandard EA models. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EANativeRecoding
  EABoundedReverseInduction EAAckermannBits EAAckermannExtensionality
  EAAckermannNumerals EAAckermannOrdinalSemantics EAAckermannOrdinalTrace.
Unset Implicit Arguments.

Definition eao_fields_agree M c w d v i := forall a b,
  ean_field M c w i a -> ean_field M d v i b -> er_equality M a b.
Definition eao_agreement_predicate := bounded_forall (Var 1)
  (bounded_forall (Var 4)
    (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
      (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0)) (Eq (Var 1) (Var 0))))).

Lemma eao_agreement_delta0 : delta0b TEA eao_agreement_predicate = true.
Proof. reflexivity. Qed.
Lemma eao_agreement_scoped : scoped 5 eao_agreement_predicate = true.
Proof. reflexivity. Qed.

Section Uniqueness.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eao_set_successor_unique a a' b b' : er_equality M a a' ->
  eaa_set_successor M a b -> eaa_set_successor M a' b' -> er_equality M b b'.
Proof.
  intros E Hb Hb'. apply (eaa_extensionality M classic HM). intro i. rewrite (Hb i), (Hb' i).
  split; intros [H|H].
  - left. exact (er_eq_trans M A i a a' H E).
  - right. exact (proj1 (eaa_member_proper M classic HM i i a a' (er_eq_refl M A i) E) H).
  - left. exact (er_eq_trans M A i a' a H (er_eq_sym M A a a' E)).
  - right. exact (proj2 (eaa_member_proper M classic HM i i a a' (er_eq_refl M A i) E) H).
Qed.

Lemma eao_agreement_denote rho c w d v i :
  er_formula_denote M
    (er_extend M i (er_extend M c (er_extend M w (er_extend M d (er_extend M v rho)))))
    eao_agreement_predicate <-> eao_fields_agree M c w d v i.
Proof.
  pose (tau := er_extend M i (er_extend M c (er_extend M w (er_extend M d (er_extend M v rho))))).
  fold tau. unfold eao_agreement_predicate.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c ltac:(enc_eval A)).
  assert (E : forall a, er_formula_denote M (er_extend M a tau)
      (bounded_forall (Var 4)
        (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
          (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0)) (Eq (Var 1) (Var 0))))) <->
      forall b, er_order M b d -> ean_field M c w i a -> ean_field M d v i b -> er_equality M a b).
  { intro a. rewrite (enc_bounded_forall_denote M A (er_extend M a tau) (Var 4) _ d ltac:(enc_eval A)).
    assert (F : forall b, er_formula_denote M (er_extend M b (er_extend M a tau))
        (Imp (field_formula (Var 3) (Var 4) (Var 2) (Var 1))
          (Imp (field_formula (Var 5) (Var 6) (Var 2) (Var 0)) (Eq (Var 1) (Var 0)))) <->
        (ean_field M c w i a -> ean_field M d v i b -> er_equality M a b)).
    { intro b. change ((er_formula_denote M (er_extend M b (er_extend M a tau))
          (field_formula (Var 3) (Var 4) (Var 2) (Var 1)) ->
        er_formula_denote M (er_extend M b (er_extend M a tau))
          (field_formula (Var 5) (Var 6) (Var 2) (Var 0)) ->
        er_formula_denote M (er_extend M b (er_extend M a tau)) (Eq (Var 1) (Var 0))) <->
        (ean_field M c w i a -> ean_field M d v i b -> er_equality M a b)).
      rewrite (ean_field_denote M classic A (er_extend M b (er_extend M a tau))
        (Var 3) (Var 4) (Var 2) (Var 1) c w i a
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (ean_field_denote M classic A (er_extend M b (er_extend M a tau))
        (Var 5) (Var 6) (Var 2) (Var 0) d v i b
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
        (ean_eq_variables M A). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. split.
  - intros H a b Ha Hb. exact (H a (ean_field_bound M classic HM c w i a Ha)
      b (ean_field_bound M classic HM d v i b Hb) Ha Hb).
  - intros H a _ b _ Ha Hb. exact (H a b Ha Hb).
Qed.

Lemma eao_agreement_definable c w d v : ean_bounded_definable M (eao_fields_agree M c w d v).
Proof.
  exists eao_agreement_predicate,
    (er_extend M c (er_extend M w (er_extend M d (er_extend M v (fun _ => er_default M))))).
  split; [exact eao_agreement_delta0 |]. intro i. apply eao_agreement_denote.
Qed.

Theorem eao_trace_fields_agree c w n B d v C :
  eao_trace M c w n B -> eao_trace M d v n C ->
  forall i, er_order M i n -> eao_fields_agree M c w d v i.
Proof.
  intros [z [sn [Hz [Hsn [Hcap [Hlast [Hhead Hedges]]]]]]]
    [zz [ssn [Hzz [Hssn [Hcap' [Hlast' [Hhead' Hedges']]]]]]].
  apply (ean_bounded_reverse_induction M classic HM (eao_fields_agree M c w d v) n).
  - apply eao_agreement_definable.
  - intros a b Ha Hb. eapply er_eq_trans; [exact A | |].
    + exact (ean_field_unique M classic HM c w n a z Ha Hlast).
    + eapply er_eq_trans; [exact A |exact (er_zero_unique M A z zz Hz Hzz) |].
      apply (er_eq_sym M A b zz). exact (ean_field_unique M classic HM d v n b zz Hb Hlast').
  - intros i si Hi Hsi Hsin IH a b Ha Hb.
    destruct (Hedges i si Hi Hsi Hsin) as [x [y [_ [_ [Hx [Hy Hxy]]]]]].
    destruct (Hedges' i si Hi Hsi Hsin) as (x' & y' & _ & _ & Hx' & Hy' & Hxy').
    eapply er_eq_trans; [exact A |exact (ean_field_unique M classic HM c w i a y Ha Hy) |].
    eapply er_eq_trans; [exact A | |].
    + exact (eao_set_successor_unique x x' y y' (IH x x' Hx Hx') Hxy Hxy').
    + apply (er_eq_sym M A b y'). exact (ean_field_unique M classic HM d v i b y' Hb Hy').
Qed.

Theorem eao_ordinal_unique k a b : eao_ordinal M k a -> eao_ordinal M k b -> er_equality M a b.
Proof.
  intros (c & w & B & z & Hz & Htrace & Ha) (d & v & C & zz & Hzz & Htrace' & Hb).
  apply (eao_trace_fields_agree c w k B d v C Htrace Htrace' z
    (ean_zero_le M classic HM z k Hz) a b Ha).
  exact (enc_field_index M classic HM d v zz z b (er_zero_unique M A zz z Hzz Hz) Hb).
Qed.

Theorem eao_ordinal_zero k a : er_zero M k -> eao_ordinal M k a -> er_zero M a.
Proof.
  intros Hk (c & w & B & z & Hz & Htrace & Hhead).
  destruct Htrace as (zz & sk & Hzz & Hsk & Hcap & Hlast & Hrest).
  assert (Ea : er_equality M a zz).
  { apply (ean_field_unique M classic HM c w k a zz); [|exact Hlast].
    exact (enc_field_index M classic HM c w z k a (er_zero_unique M A z k Hz Hk) Hhead). }
  exact (proj2 (er_zero_proper M A a zz Ea) Hzz).
Qed.

End Uniqueness.

Print Assumptions eao_agreement_delta0.
Print Assumptions eao_trace_fields_agree.
Print Assumptions eao_ordinal_unique.
Print Assumptions eao_ordinal_zero.
