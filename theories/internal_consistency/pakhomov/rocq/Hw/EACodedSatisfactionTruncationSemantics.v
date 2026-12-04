(** Exact native meaning of fixed-capacity assignment truncation. *)
From Hw Require Import Syntax Theories ArithmeticGraphs
  EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers
  EANativeCodingSyntax EANativeEvalTactics EANativeFieldSemantics EANativeFields
  EANativeRecodingSyntax EANativeRecodingSemantics EACodedSatisfactionTruncationSyntax.
Unset Implicit Arguments.

Definition ecs_capacity M D k capacity := exists slots length,
  er_successor M k slots /\ er_multiplication M D slots length /\ er_exponent M length capacity.
Definition ecs_truncated_push M assignment D capacity value output := exists k,
  er_order M k capacity /\ ecs_capacity M D k capacity /\ exists raw,
    ean_prepend M assignment D value raw /\ enc_recoded M raw D output D k.

Section Semantics.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ecs_capacity_denote rho tD tk tc D k capacity :
  er_term_denote M rho tD D -> er_term_denote M rho tk k -> er_term_denote M rho tc capacity ->
  (er_formula_denote M rho (Eq tc (exp2 (mul tD (succ tk)))) <-> ecs_capacity M D k capacity).
Proof.
  intros HD Hk Hcapacity. destruct (er_unary_total M A 0 k) as [slots Hslots],
    (er_binary_total M A 1 D slots) as [length Hlength].
  rewrite (enc_eq_value M A rho tc (exp2 (mul tD (succ tk))) capacity Hcapacity),
    (erv_unary M A rho 1 (mul tD (succ tk)) length capacity ltac:(enc_eval A)).
  split.
  - intro H. exists slots,length. auto.
  - intros [slots' [length' [Hs [Hl He]]]].
    assert (Eslots : er_equality M slots slots') by (exact (er_unary_unique M A 0 k slots slots' Hslots Hs)).
    assert (Elength : er_equality M length length').
    { apply (er_binary_unique M A 1 D slots length length' Hlength).
      exact (proj2 (er_binary_proper M A 1 D D slots slots' length' length'
        (er_eq_refl M A D) Eslots (er_eq_refl M A length')) Hl). }
    exact (proj2 (er_unary_proper M A 1 length length' capacity capacity Elength (er_eq_refl M A capacity)) He).
Qed.

Lemma ecs_raw_push_eval rho ta tD tv a D v raw :
  er_term_denote M rho ta a -> er_term_denote M rho tD D -> er_term_denote M rho tv v ->
  ean_prepend M a D v raw -> er_term_denote M rho (ecs_raw_push_term ta tD tv) raw.
Proof. intros Ha HD Hv [e [p [He [Hp Hraw]]]]. unfold ecs_raw_push_term. enc_eval A. Qed.

Theorem ecs_truncated_push_denote rho ta tD tc tv tb a D capacity v b :
  er_term_denote M rho ta a -> er_term_denote M rho tD D -> er_term_denote M rho tc capacity ->
  er_term_denote M rho tv v -> er_term_denote M rho tb b ->
  (er_formula_denote M rho (ecs_truncated_push_formula ta tD tc tv tb) <->
   ecs_truncated_push M a D capacity v b).
Proof.
  intros Ha HD Hcapacity Hv Hb. unfold ecs_truncated_push_formula, ecs_truncated_push.
  rewrite (enc_bounded_exists_denote M classic A rho tc _ capacity Hcapacity).
  split.
  - intros [k [Hk H]]. apply (er_and_denote M classic) in H as [Hcap Hrec].
    apply (proj1 (ecs_capacity_denote (er_extend M k rho) (ren_term S tD) (Var 0) (ren_term S tc)
      D k capacity ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A))) in Hcap.
    destruct (ean_prepend_total M HM a D v) as [raw Hraw]. exists k. split; [exact Hk|]. split; [exact Hcap|].
    exists raw. split; [exact Hraw|].
    exact (proj1 (enc_recoded_denote M classic HM (er_extend M k rho)
      (ecs_raw_push_term (ren_term S ta) (ren_term S tD) (ren_term S tv))
      (ren_term S tD) (ren_term S tb) (ren_term S tD) (Var 0) raw D b D k
      (ecs_raw_push_eval (er_extend M k rho) (ren_term S ta) (ren_term S tD) (ren_term S tv)
        a D v raw ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hraw)
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hrec).
  - intros [k [Hk [Hcap [raw [Hraw Hrec]]]]]. exists k. split; [exact Hk|].
    apply (proj2 (er_and_denote M classic _ _ _)). split.
    + exact (proj2 (ecs_capacity_denote (er_extend M k rho) (ren_term S tD) (Var 0) (ren_term S tc)
        D k capacity ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hcap).
    + exact (proj2 (enc_recoded_denote M classic HM (er_extend M k rho)
      (ecs_raw_push_term (ren_term S ta) (ren_term S tD) (ren_term S tv))
      (ren_term S tD) (ren_term S tb) (ren_term S tD) (Var 0) raw D b D k
      (ecs_raw_push_eval (er_extend M k rho) (ren_term S ta) (ren_term S tD) (ren_term S tv)
        a D v raw ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) Hraw)
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)) Hrec).
Qed.

End Semantics.

Print Assumptions ecs_capacity_denote.
Print Assumptions ecs_truncated_push_denote.
