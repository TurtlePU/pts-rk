(** A supplied native variable graph already carries the numerical
    payload bound needed by the literal H grammar base clause. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeCodingSyntax EANativeEvalTactics EANativeOrder EANativeCodingAlgebra
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofNativeAtomsValues
  EAProofNativeAtomsBounds EAProofNativeSyntaxPatterns.
Import ListNotations.
Unset Implicit Arguments.

Section NativeVariableBounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eana_atom_bound n c : eana_atom M n c -> er_order M n c.
Proof.
  intro H. destruct (ean_order_total M classic HM n c) as [Hnc|Hcn]; [exact Hnc|].
  destruct (er_binary_total M A 0 n n) as [nn Hnn]. exfalso.
  exact (eana_atom_twice M classic HM n c nn H Hnn
    (ean_order_transitive M classic HM c n nn Hcn (ean_add_lower_left M classic HM n n nn Hnn))).
Qed.

Theorem eana_var_payload_bound n c : eas_var_graph M n c -> er_order M n c.
Proof.
  intro H. pose (rho := enc_values M [n;c]).
  destruct (er_term_total M A rho (eap_literal 4%N)) as [four Hfour].
  unfold eas_var_graph, eap_h_var_formula in H. fold rho in H.
  apply (proj1 (eas_pattern_values_denote M classic HM rho eap_var_pattern
    (fun _ => eap_literal 4%N) (fun _ => Var 0) (fun _ => four) (fun _ => n) (Var 1) c
    ltac:(intro; exact Hfour) ltac:(enc_eval A) ltac:(enc_eval A))) in H.
  destruct H as (a & b & Ha & Hb & Hfork & Hfixed & Hatom).
  exact (ean_order_transitive M classic HM n b c (eana_atom_bound n b Hatom) Hb).
Qed.

End NativeVariableBounds.
Print Assumptions eana_var_payload_bound.
