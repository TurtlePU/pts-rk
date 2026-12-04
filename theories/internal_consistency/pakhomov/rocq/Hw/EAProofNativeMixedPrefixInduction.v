(** Explicit bounded comparison invariant between an H term diagram and
    source codes selected by an arbitrary raw term-transform diagram. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EAAckermannBits EAProofSyntaxTable EAProofSyntaxTransformTables
  EAProofNativePrefixInduction EAProofNativeTransformValues.
Import ListNotations.
Unset Implicit Arguments.

Definition epr_mixed_tail C W table x y := bounded_forall C
  (Imp (eapt_selected2 (ren_term S table) (ren_term S C) (ren_term S y) (Var 0))
    (epr_compare_formula (ren_term S W) (ren_term S x) (ren_term S y))).
Definition epr_mixed_formula hcap C W HT table x :=
  Imp (le x hcap) (Imp (eap_selected_formula HT x)
    (bounded_forall C (epr_mixed_tail (ren_term S C) (ren_term S W) (ren_term S table)
      (ren_term S x) (Var 0)))).
Definition epr_mixed_template := epr_mixed_formula (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 0).
Definition epr_mixed_property M hcap C W HT table x :=
  er_order M x hcap -> eaa_member M x HT -> forall y out,
    er_order M y C -> er_order M out C -> eant_selected2 M table C y out -> epr_compare M W x y.

Theorem epr_mixed_delta0 : delta0b TEA epr_mixed_template = true.
Proof. reflexivity. Qed.
Theorem epr_mixed_scoped : scoped 6 epr_mixed_template = true.
Proof. reflexivity. Qed.

Section Denotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma epr_mixed_tail_denote rho tC tW tt tx ty C W table x y :
  er_term_denote M rho tC C -> er_term_denote M rho tW W -> er_term_denote M rho tt table ->
  er_term_denote M rho tx x -> er_term_denote M rho ty y ->
  (er_formula_denote M rho (epr_mixed_tail tC tW tt tx ty) <->
    forall out, er_order M out C -> eant_selected2 M table C y out -> epr_compare M W x y).
Proof.
  intros HC HW Ht Hx Hy. unfold epr_mixed_tail. rewrite (enc_bounded_forall_denote M A rho tC _ C HC).
  assert (E : forall out, er_formula_denote M (er_extend M out rho)
    (Imp (eapt_selected2 (ren_term S tt) (ren_term S tC) (ren_term S ty) (Var 0))
      (epr_compare_formula (ren_term S tW) (ren_term S tx) (ren_term S ty))) <->
    (eant_selected2 M table C y out -> epr_compare M W x y)).
  { intro out. change ((er_formula_denote M (er_extend M out rho)
      (eapt_selected2 (ren_term S tt) (ren_term S tC) (ren_term S ty) (Var 0)) ->
      er_formula_denote M (er_extend M out rho)
        (epr_compare_formula (ren_term S tW) (ren_term S tx) (ren_term S ty))) <->
      (eant_selected2 M table C y out -> epr_compare M W x y)).
    rewrite (eant_selected2_denote M classic HM (er_extend M out rho) (ren_term S tt) (ren_term S tC)
      (ren_term S ty) (Var 0) table C y out ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (epr_compare_denote M classic HM (er_extend M out rho) (ren_term S tW) (ren_term S tx) (ren_term S ty)
        W x y ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem epr_mixed_denote hcap C W HT table x :
  er_formula_denote M (er_extend M x (enc_values M [hcap;C;W;HT;table])) epr_mixed_template <->
  epr_mixed_property M hcap C W HT table x.
Proof.
  unfold epr_mixed_template, epr_mixed_formula, epr_mixed_property.
  pose (rho := er_extend M x (enc_values M [hcap;C;W;HT;table])). fold rho.
  change ((er_formula_denote M rho (le (Var 0) (Var 1)) ->
    er_formula_denote M rho (eap_selected_formula (Var 4) (Var 0)) ->
    er_formula_denote M rho (bounded_forall (Var 2)
      (epr_mixed_tail (ren_term S (Var 2)) (ren_term S (Var 3)) (ren_term S (Var 5)) (ren_term S (Var 0)) (Var 0)))) <->
    (er_order M x hcap -> eaa_member M x HT -> forall y out,
      er_order M y C -> er_order M out C -> eant_selected2 M table C y out -> epr_compare M W x y)).
  rewrite (er_le_values M A rho (Var 0) (Var 1) x hcap ltac:(enc_eval A) ltac:(enc_eval A)),
    (eaa_member_denote M classic HM rho (Var 0) (Var 4) x HT ltac:(enc_eval A) ltac:(enc_eval A)),
    (enc_bounded_forall_denote M A rho (Var 2) _ C ltac:(enc_eval A)).
  setoid_rewrite (fun y => epr_mixed_tail_denote (er_extend M y rho)
    (ren_term S (Var 2)) (ren_term S (Var 3)) (ren_term S (Var 5)) (ren_term S (Var 0)) (Var 0)
    C W table x y ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  split; intros H Hx Hb y out Hy Ho; exact (H Hx Hb y Hy out Ho).
Qed.

Theorem epr_mixed_definable hcap C W HT table :
  ean_bounded_definable M (epr_mixed_property M hcap C W HT table).
Proof.
  exists epr_mixed_template,(enc_values M [hcap;C;W;HT;table]).
  split; [exact epr_mixed_delta0|apply epr_mixed_denote].
Qed.
End Denotation.
Print Assumptions epr_mixed_definable.
