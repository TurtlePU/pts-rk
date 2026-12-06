(** The uniform ordinal construction uses only this explicit, checked Delta0
    induction predicate.  Its trace payload is bounded by 2^(B*(k+1)). *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeOrder
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecoding
  EAAckermannOrdinalSyntax EAAckermannOrdinalSemantics.
Unset Implicit Arguments.

Definition eao_environment M rho c w n B k :=
  er_extend M k (er_extend M c (er_extend M w (er_extend M n (er_extend M B rho)))).

Section OrdinalDefinability.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eao_sum_lt_denote rho ti tk tn i k n :
  er_term_denote M rho ti i -> er_term_denote M rho tk k -> er_term_denote M rho tn n ->
  (er_formula_denote M rho (Not (le tn (add ti tk))) <-> eao_sum_lt M i k n).
Proof.
  intros Hi Hk Hn. destruct (er_binary_total M A 0 i k) as [v Hv].
  change ((~ er_formula_denote M rho (le tn (add ti tk))) <-> eao_sum_lt M i k n).
  rewrite (er_le_values M A rho tn (add ti tk) n v Hn ltac:(enc_eval A)). split.
  - intro H. exists v. auto.
  - intros [u [Hu H]]. intro Hnv. apply H.
    exact (proj2 (er_order_proper M A n n u v (er_eq_refl M A n)
      (er_binary_unique M A 0 i k u v Hu Hv)) Hnv).
Qed.

Theorem eao_result_capacity d B k t sk p cap :
  er_successor M k sk -> er_multiplication M B sk p -> er_exponent M p cap ->
  eao_result M d B k t -> er_order M d cap.
Proof.
  intros Hsk Hp Hcap [[z [s [Hz [Hs [Hseq Hrest]]]]] Hhead].
  apply (enc_sequence_capacity M classic HM d B sk p cap Hp Hcap).
  exact (proj1 (ean_sequence_bound_proper M A d d B B s sk
    (er_eq_refl M A d) (er_eq_refl M A B) (er_unary_unique M A 0 k s sk Hs Hsk)) Hseq).
Qed.

Lemma eao_stage_result_denote rho c w n B k i t d :
  er_formula_denote M (er_extend M d (er_extend M t (er_extend M i
    (eao_environment M rho c w n B k)))) eao_stage_result <-> eao_result M d B k t.
Proof.
  pose (tau := er_extend M d (er_extend M t (er_extend M i
    (eao_environment M rho c w n B k)))). fold tau.
  destruct (er_zero_total M A) as [z Hz]. unfold eao_stage_result.
  rewrite (er_and_denote M classic),
    (eao_trace_denote M classic HM tau (Var 0) (Var 7) (Var 3) (Var 7) d B k B
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_exists_denote M classic A tau (Var 7) _ B ltac:(enc_eval A)).
  assert (E : forall a, er_formula_denote M (er_extend M a tau)
      (And (field_formula (Var 1) (Var 8) zero (Var 0)) (Not (le (Var 2) (Var 0)))) <->
      ean_field M d B z a /\ ~ er_order M t a).
  { intro a. rewrite (er_and_denote M classic),
      (ean_field_denote M classic A (er_extend M a tau) (Var 1) (Var 8) zero (Var 0)
        d B z a ltac:(enc_eval A) ltac:(enc_eval A) Hz ltac:(enc_eval A)).
    change ((ean_field M d B z a /\ ~ er_formula_denote M (er_extend M a tau)
      (le (Var 2) (Var 0))) <-> ean_field M d B z a /\ ~er_order M t a).
    rewrite (er_le_values M A (er_extend M a tau) (Var 2) (Var 0) t a
      ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. split.
  - intros [H [a [Ha [Hf Ht]]]]. split; [exact H|]. exists z,a. auto.
  - intros [H [zz [a [Hzz [Ha [Hf Ht]]]]]]. split; [exact H|].
    exists a. split; [exact Ha|]. split; [|exact Ht].
    exact (enc_field_index M classic HM d B zz z a (er_zero_unique M A zz z Hzz Hz) Hf).
Qed.

Lemma eao_stage_body_denote rho c w n B k i t :
  er_formula_denote M (er_extend M t (er_extend M i (eao_environment M rho c w n B k)))
    eao_stage_body <->
  (eao_sum_lt M i k n -> ean_field M c w i t -> exists d, eao_result M d B k t).
Proof.
  pose (tau := er_extend M t (er_extend M i (eao_environment M rho c w n B k))). fold tau.
  destruct (er_unary_total M A 0 k) as [sk Hsk],
    (er_binary_total M A 1 B sk) as [p Hp], (er_unary_total M A 1 p) as [cap Hcap].
  unfold eao_stage_body. change
    ((er_formula_denote M tau (Not (le (Var 5) (add (Var 1) (Var 2)))) ->
      er_formula_denote M tau (field_formula (Var 3) (Var 4) (Var 1) (Var 0)) ->
      er_formula_denote M tau
        (bounded_exists (exp2 (mul (Var 6) (succ (Var 2)))) eao_stage_result)) <->
      (eao_sum_lt M i k n -> ean_field M c w i t -> exists d, eao_result M d B k t)).
  rewrite (eao_sum_lt_denote tau (Var 1) (Var 2) (Var 5) i k n
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (ean_field_denote M classic A tau (Var 3) (Var 4) (Var 1) (Var 0) c w i t
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_exists_denote M classic A tau (exp2 (mul (Var 6) (succ (Var 2)))) _ cap
      ltac:(enc_eval A)).
  unfold tau. setoid_rewrite eao_stage_result_denote. split.
  - intros H Hsum Hfield. destruct (H Hsum Hfield) as [d [_ Hd]]. now exists d.
  - intros H Hsum Hfield. destruct (H Hsum Hfield) as [d Hd]. exists d. split; [|exact Hd].
    exact (eao_result_capacity d B k t sk p cap Hsk Hp Hcap Hd).
Qed.

Theorem eao_stage_predicate_denote rho c w n B k :
  er_formula_denote M (eao_environment M rho c w n B k) eao_stage_predicate <->
  eao_stage M c w n B k.
Proof.
  unfold eao_stage_predicate.
  rewrite (enc_bounded_forall_denote M A (eao_environment M rho c w n B k)
    (Var 3) _ n ltac:(enc_eval A)).
  assert (E : forall i, er_formula_denote M (er_extend M i (eao_environment M rho c w n B k))
    (bounded_forall (Var 5) eao_stage_body) <->
    forall t, er_order M t B -> eao_sum_lt M i k n -> ean_field M c w i t ->
      exists d, eao_result M d B k t).
  { intro i. rewrite (enc_bounded_forall_denote M A
      (er_extend M i (eao_environment M rho c w n B k)) (Var 5) _ B ltac:(enc_eval A)).
    setoid_rewrite eao_stage_body_denote. reflexivity. }
  setoid_rewrite E. unfold eao_stage. split; intros H i t Hi Ht; apply H; assumption.
Qed.

Theorem eao_stage_bounded_definable c w n B : ean_bounded_definable M (eao_stage M c w n B).
Proof.
  exists eao_stage_predicate,
    (er_extend M c (er_extend M w (er_extend M n (er_extend M B (fun _ => er_default M))))).
  split; [exact eao_stage_delta0|]. intro k. apply eao_stage_predicate_denote.
Qed.

End OrdinalDefinability.

Print Assumptions eao_stage_predicate_denote.
Print Assumptions eao_stage_bounded_definable.
