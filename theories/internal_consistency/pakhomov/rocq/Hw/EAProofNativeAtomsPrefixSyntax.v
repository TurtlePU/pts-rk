(** The bounded parsing invariant used for native Atom cancellation.
    Slots zero and one are the left code and payload.  The five parameters
    are the right payload array, code array, width, last position, and a
    fixed bound for the common output and its suffixes. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EANativeInduction EANativeCodingSyntax
  EANativeEvalTactics EANativeFieldSemantics EANativeRelationTrace
  EAProofSyntaxV1 EAProofNativeSyntaxValues.
Import ListNotations.
Unset Implicit Arguments.

Definition eana_parse_formula :=
  bounded_forall (Var 5) (bounded_forall (Var 3) (bounded_forall (Var 5)
    (bounded_forall (Var 9) (bounded_forall (Var 10) (bounded_forall (Var 11)
      (Imp (field_formula (Var 8) (Var 10) (Var 5) (Var 4))
        (Imp (field_formula (Var 9) (Var 10) (Var 5) (Var 3))
          (Imp (eap_concat_formula (Var 6) (Var 2) (Var 0))
            (Imp (eap_concat_formula (Var 3) (Var 1) (Var 0))
              (And (Eq (Var 7) (Var 4)) (Eq (Var 2) (Var 1)))))))))))).
Definition eana_parse M payload codes width k cap n c :=
  forall j, er_order M j k -> forall m, er_order M m payload -> forall d, er_order M d codes ->
  forall s, er_order M s cap -> forall t, er_order M t cap -> forall out, er_order M out cap ->
    ean_field M payload width j m -> ean_field M codes width j d ->
    eas_concat_values M c s out -> eas_concat_values M d t out ->
    er_equality M n m /\ er_equality M s t.

Lemma eana_parse_delta0 : delta0b TEA eana_parse_formula = true.
Proof.
  apply delta0b_correct. split.
  - unfold eana_parse_formula. do 6 (apply bounded_forall_language; [reflexivity|]).
    cbn [formula_wf]. rewrite !field_formula_language by reflexivity.
    rewrite !eap_concat_language by reflexivity. reflexivity.
  - unfold eana_parse_formula. do 6 apply bounded_forall_bounded.
    apply B_Imp; [apply field_formula_bounded|]. apply B_Imp; [apply field_formula_bounded|].
    apply B_Imp; [apply eap_concat_bounded|]. apply B_Imp; [apply eap_concat_bounded|].
    apply arithmetic_bounded_and; apply B_Eq.
Qed.

Section ParseDenotation.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Local Lemma eana_all_variable rho i p :
  er_formula_denote M rho (bounded_forall (Var i) p) <->
  forall x, er_order M x (rho i) -> er_formula_denote M (er_extend M x rho) p.
Proof. apply (enc_bounded_forall_denote M A). enc_eval A. Qed.
Local Lemma eana_imp_denote rho p q :
  er_formula_denote M rho (Imp p q) <-> (er_formula_denote M rho p -> er_formula_denote M rho q).
Proof. reflexivity. Qed.
Local Lemma eana_field_variables rho a b i v :
  er_formula_denote M rho (field_formula (Var a) (Var b) (Var i) (Var v)) <->
  ean_field M (rho a) (rho b) (rho i) (rho v).
Proof. apply (ean_field_denote M classic A); enc_eval A. Qed.
Local Lemma eana_concat_variables rho a b c :
  er_formula_denote M rho (eap_concat_formula (Var a) (Var b) (Var c)) <->
  eas_concat_values M (rho a) (rho b) (rho c).
Proof. apply (eas_concat_values_denote M classic HM); enc_eval A. Qed.

Lemma eana_parse_raw_denote rho : er_formula_denote M rho eana_parse_formula <->
  eana_parse M (rho 2) (rho 3) (rho 4) (rho 5) (rho 6) (rho 1) (rho 0).
Proof.
  unfold eana_parse_formula. do 6 setoid_rewrite eana_all_variable.
  do 4 setoid_rewrite eana_imp_denote.
  setoid_rewrite eana_field_variables. setoid_rewrite eana_concat_variables.
  setoid_rewrite (er_and_denote M classic). setoid_rewrite (ean_eq_variables M A).
  reflexivity.
Qed.
Theorem eana_parse_denote payload codes width k cap n c :
  enrt_relation M (enc_values M [payload;codes;width;k;cap]) eana_parse_formula n c <->
  eana_parse M payload codes width k cap n c.
Proof. exact (eana_parse_raw_denote (er_extend M c (er_extend M n (enc_values M [payload;codes;width;k;cap])))). Qed.

End ParseDenotation.
Print Assumptions eana_parse_delta0.
Print Assumptions eana_parse_denote.
