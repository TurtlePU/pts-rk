(** Bit extensionality proved by an actual bounded EA induction predicate.
    Halving reduces a common code bound, so no standard-finiteness argument
    about the carrier is used. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EAAckermannSyntax EAAckermannBits.
Import ListNotations.
Unset Implicit Arguments.

Definition eaa_equal_bits M a b n := forall i, er_order M i n ->
  (eaa_member M i a <-> eaa_member M i b).
Definition eaa_bounded_extensionality M n := forall a b,
  er_order M a n -> er_order M b n -> eaa_equal_bits M a b n -> er_equality M a b.

Section Extensionality.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Theorem eaa_equal_bits_denote rho ta tb tn a b n :
  er_term_denote M rho ta a -> er_term_denote M rho tb b -> er_term_denote M rho tn n ->
  (er_formula_denote M rho (eaa_equal_bits_formula ta tb tn) <-> eaa_equal_bits M a b n).
Proof.
  intros Ha Hb Hn. unfold eaa_equal_bits_formula, eaa_equal_bits.
  rewrite (enc_bounded_forall_denote M A rho tn _ n Hn).
  assert (E : forall i, er_formula_denote M (er_extend M i rho)
    (Iff (eaa_member_formula (Var 0) (ren_term S ta))
      (eaa_member_formula (Var 0) (ren_term S tb))) <->
    (eaa_member M i a <-> eaa_member M i b)).
  { intro i. rewrite (er_iff_denote M classic).
    rewrite (eaa_member_denote M classic HM (er_extend M i rho) (Var 0) (ren_term S ta) i a
      ltac:(enc_eval A) ltac:(enc_eval A)).
    rewrite (eaa_member_denote M classic HM (er_extend M i rho) (Var 0) (ren_term S tb) i b
      ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eaa_extensionality_predicate_denote rho n :
  er_formula_denote M (er_extend M n rho) eaa_extensionality_predicate <->
  eaa_bounded_extensionality M n.
Proof.
  unfold eaa_extensionality_predicate.
  rewrite (enc_bounded_forall_denote M A (er_extend M n rho) (Var 0) _ n ltac:(enc_eval A)).
  assert (E : forall a, er_formula_denote M (er_extend M a (er_extend M n rho))
    (bounded_forall (Var 1)
      (Imp (eaa_equal_bits_formula (Var 1) (Var 0) (Var 2)) (Eq (Var 1) (Var 0)))) <->
    forall b, er_order M b n -> (eaa_equal_bits M a b n -> er_equality M a b)).
  { intro a. rewrite (enc_bounded_forall_denote M A (er_extend M a (er_extend M n rho))
      (Var 1) _ n ltac:(enc_eval A)).
    assert (F : forall b, er_formula_denote M (er_extend M b (er_extend M a (er_extend M n rho)))
      (Imp (eaa_equal_bits_formula (Var 1) (Var 0) (Var 2)) (Eq (Var 1) (Var 0))) <->
      (eaa_equal_bits M a b n -> er_equality M a b)).
    { intro b. change ((er_formula_denote M (er_extend M b (er_extend M a (er_extend M n rho)))
        (eaa_equal_bits_formula (Var 1) (Var 0) (Var 2)) ->
        er_formula_denote M (er_extend M b (er_extend M a (er_extend M n rho)))
          (Eq (Var 1) (Var 0))) <-> (eaa_equal_bits M a b n -> er_equality M a b)).
      rewrite (eaa_equal_bits_denote (er_extend M b (er_extend M a (er_extend M n rho)))
        (Var 1) (Var 0) (Var 2) a b n ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
      rewrite (ean_eq_variables M A). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold eaa_bounded_extensionality. split; intros H a b Ha Hb; apply H; assumption.
Qed.

Theorem eaa_extensionality_bounded bound : eaa_bounded_extensionality M bound.
Proof.
  apply (ean_definable_induction M classic HM (eaa_bounded_extensionality M)).
  - exists eaa_extensionality_predicate, (enc_values M []). split.
    + exact eaa_extensionality_predicate_delta0.
    + apply eaa_extensionality_predicate_denote.
  - intros z Hz a b Ha Hb _. eapply er_eq_trans; [exact A| |apply er_eq_sym; [exact A|]].
    + exact (proj1 (erb_order_zero M B a z Hz) Ha).
    + exact (proj1 (erb_order_zero M B b z Hz) Hb).
  - intros n sn Hsn IH a b Ha Hb E.
    destruct (eaa_one_total M HM) as [o Ho].
    destruct (ean_shift_total M classic HM a o) as [q [_ Hq]],
      (ean_shift_total M classic HM b o) as [r [_ Hr]].
    assert (Eqr : er_equality M q r).
    { apply IH.
      - exact (eaa_shift_successor_bound M classic HM a n sn q o Ho Hsn Ha Hq).
      - exact (eaa_shift_successor_bound M classic HM b n sn r o Ho Hsn Hb Hr).
      - intros i Hi. destruct (er_unary_total M A 0 i) as [si Hsi].
        rewrite (eaa_member_shift M classic HM a q o i si Ho Hsi Hq),
          (eaa_member_shift M classic HM b r o i si Ho Hsi Hr).
        apply E. exact (proj1 (ean_successor_order M classic HM i n si sn Hsi Hsn) Hi). }
    destruct (er_zero_total M A) as [z Hz].
    destruct (ean_field_total M classic HM a o z) as [u [_ Hu]],
      (ean_field_total M classic HM b o z) as [v [_ Hv]].
    apply (eaa_prepend_unique M HM q r o u v a b Eqr).
    + apply (eaa_fields_equal M classic HM a b o z u v Ho Hu Hv), E.
      exact (ean_zero_le M classic HM z sn Hz).
    + exact (ean_field_decomposition M classic HM a o q z u Hz Hq Hu).
    + exact (ean_field_decomposition M classic HM b o r z v Hz Hr Hv).
Qed.

Theorem eaa_extensionality a b :
  (forall i, eaa_member M i a <-> eaa_member M i b) -> er_equality M a b.
Proof.
  intro E. destruct (ean_order_total M classic HM a b) as [Hab|Hba].
  - exact (eaa_extensionality_bounded b a b Hab (ean_order_reflexive M classic HM b) (fun i _ => E i)).
  - exact (eaa_extensionality_bounded a a b (ean_order_reflexive M classic HM a) Hba (fun i _ => E i)).
Qed.

End Extensionality.

Print Assumptions eaa_extensionality_predicate_denote.
Print Assumptions eaa_extensionality_bounded.
Print Assumptions eaa_extensionality.
