(** Bounded comparison of two native positive Atom encodings with the
    same payload.  The invariant quantifies only positions and fields of
    the supplied right trace. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EANativeFieldSemantics EANativeRelationTrace.
Import ListNotations.
Unset Implicit Arguments.

Definition eana_output_formula :=
  bounded_forall (Var 5) (bounded_forall (Var 3) (bounded_forall (Var 5)
    (Imp (field_formula (Var 5) (Var 7) (Var 2) (Var 1))
      (Imp (field_formula (Var 6) (Var 7) (Var 2) (Var 0))
        (Imp (Eq (Var 4) (Var 1)) (Eq (Var 3) (Var 0))))))).
Definition eana_output M payload codes width k n c :=
  forall j, er_order M j k -> forall m, er_order M m payload -> forall d, er_order M d codes ->
    ean_field M payload width j m -> ean_field M codes width j d ->
    er_equality M n m -> er_equality M c d.

Lemma eana_output_delta0 : delta0b TEA eana_output_formula = true.
Proof.
  apply delta0b_correct. split.
  - unfold eana_output_formula. do 3 (apply bounded_forall_language; [reflexivity|]).
    cbn [formula_wf]. rewrite !field_formula_language by reflexivity. reflexivity.
  - unfold eana_output_formula. do 3 apply bounded_forall_bounded.
    apply B_Imp; [apply field_formula_bounded|]. apply B_Imp; [apply field_formula_bounded|].
    apply B_Imp; apply B_Eq.
Qed.

Section FunctionalityDenotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Lemma eana_output_all rho i p : er_formula_denote M rho (bounded_forall (Var i) p) <->
  forall x, er_order M x (rho i) -> er_formula_denote M (er_extend M x rho) p.
Proof. apply (enc_bounded_forall_denote M A). enc_eval A. Qed.
Local Lemma eana_output_imp rho p q : er_formula_denote M rho (Imp p q) <->
  (er_formula_denote M rho p -> er_formula_denote M rho q).
Proof. reflexivity. Qed.
Local Lemma eana_output_field rho a b i v :
  er_formula_denote M rho (field_formula (Var a) (Var b) (Var i) (Var v)) <->
  ean_field M (rho a) (rho b) (rho i) (rho v).
Proof. apply (ean_field_denote M classic A); enc_eval A. Qed.
Lemma eana_output_raw_denote rho : er_formula_denote M rho eana_output_formula <->
  eana_output M (rho 2) (rho 3) (rho 4) (rho 5) (rho 1) (rho 0).
Proof.
  unfold eana_output_formula. do 3 setoid_rewrite eana_output_all.
  do 3 setoid_rewrite eana_output_imp.
  setoid_rewrite eana_output_field. setoid_rewrite (ean_eq_variables M A). reflexivity.
Qed.
Theorem eana_output_denote payload codes width k n c :
  enrt_relation M (enc_values M [payload;codes;width;k]) eana_output_formula n c <->
  eana_output M payload codes width k n c.
Proof. exact (eana_output_raw_denote (er_extend M c (er_extend M n (enc_values M [payload;codes;width;k])))). Qed.

End FunctionalityDenotation.
Print Assumptions eana_output_delta0.
Print Assumptions eana_output_denote.
