(** The bounded target-projection comparison invariant for raw formula
    transformations, with native depth, source and output witnesses. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAAckermannBits EAProofSyntaxTable EAProofSyntaxTransformTables
  EAProofNativePrefixInduction EAProofNativeTransformValues.
Import ListNotations.
Unset Implicit Arguments.

Definition epr_mixed_formula_target_template :=
  Imp (le (Var 0) (Var 1)) (Imp (eap_selected_formula (Var 4) (Var 0))
    (bounded_forall (Var 2) (bounded_forall (Var 3) (bounded_forall (Var 4)
      (Imp (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))
        (epr_compare_formula (Var 6) (Var 3) (Var 0))))))).
Definition epr_mixed_formula_target_property M hcap C W HF table x :=
  er_order M x hcap -> eaa_member M x HF -> forall depth y out,
    er_order M depth C -> er_order M y C -> er_order M out C ->
    eant_selected3 M table C depth y out -> epr_compare M W x out.

Theorem epr_mixed_formula_target_delta0 : delta0b TEA epr_mixed_formula_target_template = true.
Proof. reflexivity. Qed.
Theorem epr_mixed_formula_target_scoped : scoped 6 epr_mixed_formula_target_template = true.
Proof. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epr_mixed_formula_target_denote hcap C W HF table x :
  er_formula_denote M (er_extend M x (enc_values M [hcap;C;W;HF;table])) epr_mixed_formula_target_template <->
  epr_mixed_formula_target_property M hcap C W HF table x.
Proof.
  pose (rho := er_extend M x (enc_values M [hcap;C;W;HF;table])). fold rho.
  assert (Eout : forall depth y out, er_formula_denote M (er_extend M out (er_extend M y (er_extend M depth rho)))
    (Imp (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))
      (epr_compare_formula (Var 6) (Var 3) (Var 0))) <->
    (eant_selected3 M table C depth y out -> epr_compare M W x out)).
  { intros depth y out. pose (tau := er_extend M out (er_extend M y (er_extend M depth rho))). fold tau.
    change ((er_formula_denote M tau (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0)) ->
      er_formula_denote M tau (epr_compare_formula (Var 6) (Var 3) (Var 0))) <->
      (eant_selected3 M table C depth y out -> epr_compare M W x out)).
    rewrite (eant_selected3_denote M classic HM tau (Var 8) (Var 5) (Var 2) (Var 1) (Var 0)
      table C depth y out ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (epr_compare_denote M classic HM tau (Var 6) (Var 3) (Var 0) W x out
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  assert (Ey : forall depth y, er_formula_denote M (er_extend M y (er_extend M depth rho))
    (bounded_forall (Var 4) (Imp (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))
      (epr_compare_formula (Var 6) (Var 3) (Var 0)))) <->
    forall out, er_order M out C -> eant_selected3 M table C depth y out -> epr_compare M W x out).
  { intros depth y. rewrite (enc_bounded_forall_denote M A (er_extend M y (er_extend M depth rho))
      (Var 4) _ C ltac:(enc_eval A)). setoid_rewrite (Eout depth y). reflexivity. }
  assert (Ed : forall depth, er_formula_denote M (er_extend M depth rho)
    (bounded_forall (Var 3) (bounded_forall (Var 4)
      (Imp (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))
        (epr_compare_formula (Var 6) (Var 3) (Var 0))))) <->
    forall y, er_order M y C -> forall out, er_order M out C ->
      eant_selected3 M table C depth y out -> epr_compare M W x out).
  { intro depth. rewrite (enc_bounded_forall_denote M A (er_extend M depth rho) (Var 3) _ C ltac:(enc_eval A)).
    setoid_rewrite (Ey depth). reflexivity. }
  unfold epr_mixed_formula_target_template, epr_mixed_formula_target_property.
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (eap_selected_formula (Var 4) (Var 0)) ->
    er_formula_denote M rho (bounded_forall (Var 2) (bounded_forall (Var 3) (bounded_forall (Var 4)
      (Imp (eapt_selected3 (Var 8) (Var 5) (Var 2) (Var 1) (Var 0))
        (epr_compare_formula (Var 6) (Var 3) (Var 0))))))) <->
    (er_order M x hcap -> eaa_member M x HF -> forall depth y out,
      er_order M depth C -> er_order M y C -> er_order M out C ->
      eant_selected3 M table C depth y out -> epr_compare M W x out)).
  rewrite (er_le_values M A rho (Var 0) (Var 1) x hcap ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM rho (Var 0) (Var 4) x HF ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 2) _ C ltac:(enc_eval A)).
  setoid_rewrite Ed. split.
  - intros H Hx Hb depth y out Hd Hy Ho. exact (H Hx Hb depth Hd y Hy out Ho).
  - intros H Hx Hb depth Hd y Hy out Ho. exact (H Hx Hb depth y out Hd Hy Ho).
Qed.

Theorem epr_mixed_formula_target_definable hcap C W HF table :
  ean_bounded_definable M (epr_mixed_formula_target_property M hcap C W HF table).
Proof.
  exists epr_mixed_formula_target_template,(enc_values M [hcap;C;W;HF;table]).
  split; [exact epr_mixed_formula_target_delta0|apply epr_mixed_formula_target_denote].
Qed.
End Denotation.
Print Assumptions epr_mixed_formula_target_definable.
