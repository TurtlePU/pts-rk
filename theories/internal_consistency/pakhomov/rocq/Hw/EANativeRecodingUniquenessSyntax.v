(** The actual bounded induction invariant for packed-field extensionality. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EANativeRecodingSyntax EANativeRecodingSemantics.
Import ListNotations.
Unset Implicit Arguments.

Definition enr_unique_matrix w n a b :=
  Imp (enc_recoded_formula a w a w n) (Imp (enc_recoded_formula a w b w n) (Eq a b)).
Definition enr_unique_formula C w n := bounded_forall C
  (bounded_forall (ren_term S C)
    (enr_unique_matrix (ren_term S (ren_term S w)) (ren_term S (ren_term S n)) (Var 1) (Var 0))).
Definition enr_unique_template := enr_unique_formula (Var 1) (Var 2) (Var 0).
Definition enr_unique_property M C w n := forall a b, er_order M a C -> er_order M b C ->
  enc_recoded M a w a w n -> enc_recoded M a w b w n -> er_equality M a b.

Theorem enr_unique_delta0 : delta0b TEA enr_unique_template = true.
Proof. reflexivity. Qed.
Theorem enr_unique_scoped : scoped 3 enr_unique_template = true.
Proof. reflexivity. Qed.

Section Syntax.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma enr_unique_matrix_denote rho tw tn ta tb w n a b :
  er_term_denote M rho tw w -> er_term_denote M rho tn n ->
  er_term_denote M rho ta a -> er_term_denote M rho tb b ->
  (er_formula_denote M rho (enr_unique_matrix tw tn ta tb) <->
    (enc_recoded M a w a w n -> enc_recoded M a w b w n -> er_equality M a b)).
Proof.
  intros Hw Hn Ha Hb. unfold enr_unique_matrix.
  change ((er_formula_denote M rho (enc_recoded_formula ta tw ta tw tn) ->
    er_formula_denote M rho (enc_recoded_formula ta tw tb tw tn) ->
    er_formula_denote M rho (Eq ta tb)) <->
    (enc_recoded M a w a w n -> enc_recoded M a w b w n -> er_equality M a b)).
  rewrite (enc_recoded_denote M classic HM rho ta tw ta tw tn a w a w n Ha Hw Ha Hw Hn),
    (enc_recoded_denote M classic HM rho ta tw tb tw tn a w b w n Ha Hw Hb Hw Hn),
    (er_eq_values M A rho ta tb a b Ha Hb). reflexivity.
Qed.

Theorem enr_unique_denote C w n :
  er_formula_denote M (er_extend M n (enc_values M [C;w])) enr_unique_template <->
  enr_unique_property M C w n.
Proof.
  unfold enr_unique_template, enr_unique_formula. pose (rho := er_extend M n (enc_values M [C;w])). fold rho.
  rewrite (enc_bounded_forall_denote M A rho (Var 1) _ C ltac:(enc_eval A)).
  assert (E : forall a, er_formula_denote M (er_extend M a rho)
    (bounded_forall (ren_term S (Var 1))
      (enr_unique_matrix (ren_term S (ren_term S (Var 2))) (ren_term S (ren_term S (Var 0))) (Var 1) (Var 0))) <->
    forall b, er_order M b C -> enc_recoded M a w a w n -> enc_recoded M a w b w n -> er_equality M a b).
  { intro a. rewrite (enc_bounded_forall_denote M A (er_extend M a rho) (ren_term S (Var 1)) _ C ltac:(enc_eval A)).
    setoid_rewrite (fun b => enr_unique_matrix_denote (er_extend M b (er_extend M a rho))
      (ren_term S (ren_term S (Var 2))) (ren_term S (ren_term S (Var 0))) (Var 1) (Var 0) w n a b
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. unfold enr_unique_property. split; intros H a b Ha Hb; apply H; assumption.
Qed.

Theorem enr_unique_definable C w : ean_bounded_definable M (enr_unique_property M C w).
Proof. exists enr_unique_template,(enc_values M [C;w]). split; [exact enr_unique_delta0|apply enr_unique_denote]. Qed.

End Syntax.
Print Assumptions enr_unique_definable.
