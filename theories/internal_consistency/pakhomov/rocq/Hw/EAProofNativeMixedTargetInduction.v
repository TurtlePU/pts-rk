(** Actual Delta0 comparison with target codes of raw term transformations.
    This does not impose any H-language condition on an erased replacement. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAAckermannBits EAProofSyntaxTable EAProofSyntaxTransformTables
  EAProofNativePrefixInduction EAProofNativeTransformValues.
Import ListNotations.
Unset Implicit Arguments.

Definition epr_mixed_target_template :=
  Imp (le (Var 0) (Var 1)) (Imp (eap_selected_formula (Var 4) (Var 0))
    (bounded_forall (Var 2) (bounded_forall (Var 3)
      (Imp (eapt_selected2 (Var 7) (Var 4) (Var 1) (Var 0))
        (epr_compare_formula (Var 5) (Var 2) (Var 0)))))).
Definition epr_mixed_target_property M hcap C W HT table x :=
  er_order M x hcap -> eaa_member M x HT -> forall source out,
    er_order M source C -> er_order M out C ->
    eant_selected2 M table C source out -> epr_compare M W x out.

Theorem epr_mixed_target_delta0 : delta0b TEA epr_mixed_target_template = true.
Proof. reflexivity. Qed.
Theorem epr_mixed_target_scoped : scoped 6 epr_mixed_target_template = true.
Proof. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem epr_mixed_target_denote hcap C W HT table x :
  er_formula_denote M (er_extend M x (enc_values M [hcap;C;W;HT;table])) epr_mixed_target_template <->
  epr_mixed_target_property M hcap C W HT table x.
Proof.
  pose (rho := er_extend M x (enc_values M [hcap;C;W;HT;table])). fold rho.
  assert (Eout : forall source out, er_formula_denote M (er_extend M out (er_extend M source rho))
    (Imp (eapt_selected2 (Var 7) (Var 4) (Var 1) (Var 0))
      (epr_compare_formula (Var 5) (Var 2) (Var 0))) <->
    (eant_selected2 M table C source out -> epr_compare M W x out)).
  { intros source out. pose (tau := er_extend M out (er_extend M source rho)). fold tau.
    change ((er_formula_denote M tau (eapt_selected2 (Var 7) (Var 4) (Var 1) (Var 0)) ->
      er_formula_denote M tau (epr_compare_formula (Var 5) (Var 2) (Var 0))) <->
      (eant_selected2 M table C source out -> epr_compare M W x out)).
    rewrite (eant_selected2_denote M classic HM tau (Var 7) (Var 4) (Var 1) (Var 0)
      table C source out ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (epr_compare_denote M classic HM tau (Var 5) (Var 2) (Var 0) W x out
        ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  assert (Esource : forall source, er_formula_denote M (er_extend M source rho)
    (bounded_forall (Var 3)
      (Imp (eapt_selected2 (Var 7) (Var 4) (Var 1) (Var 0))
        (epr_compare_formula (Var 5) (Var 2) (Var 0)))) <->
    forall out, er_order M out C -> eant_selected2 M table C source out -> epr_compare M W x out).
  { intro source. rewrite (enc_bounded_forall_denote M A (er_extend M source rho) (Var 3) _ C ltac:(enc_eval A)).
    setoid_rewrite (Eout source). reflexivity. }
  unfold epr_mixed_target_template, epr_mixed_target_property.
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (eap_selected_formula (Var 4) (Var 0)) ->
    er_formula_denote M rho (bounded_forall (Var 2) (bounded_forall (Var 3)
      (Imp (eapt_selected2 (Var 7) (Var 4) (Var 1) (Var 0))
        (epr_compare_formula (Var 5) (Var 2) (Var 0)))))) <->
    (er_order M x hcap -> eaa_member M x HT -> forall source out,
      er_order M source C -> er_order M out C -> eant_selected2 M table C source out -> epr_compare M W x out)).
  rewrite (er_le_values M A rho (Var 0) (Var 1) x hcap ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM rho (Var 0) (Var 4) x HT ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 2) _ C ltac:(enc_eval A)).
  setoid_rewrite Esource. split.
  - intros H Hx Hb source out Hsource Hout. exact (H Hx Hb source Hsource out Hout).
  - intros H Hx Hb source Hsource out Hout. exact (H Hx Hb source out Hsource Hout).
Qed.

Theorem epr_mixed_target_definable hcap C W HT table :
  ean_bounded_definable M (epr_mixed_target_property M hcap C W HT table).
Proof.
  exists epr_mixed_target_template,(enc_values M [hcap;C;W;HT;table]).
  split; [exact epr_mixed_target_delta0|apply epr_mixed_target_denote].
Qed.
End Denotation.
Print Assumptions epr_mixed_target_definable.
