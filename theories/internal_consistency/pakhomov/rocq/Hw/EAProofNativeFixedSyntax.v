(** Fixed standard syntax literals in arbitrary EA models.  These helpers
    traverse only the external finite context; they never decode a native
    model value or turn a native numeral index into an external natural. *)
From Stdlib Require Import Bool.Bool NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec SyntaxCodec BitAccess ArithmeticSemantics
  EARelationalSemantics EARelationalModelLaws EANativeFiniteSemantics EAAckermannNumerals
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxH EAProofSyntaxHCorrect
  EAProofSyntaxHGuards EAProofNativeAtomsValues EAProofNativeSyntaxPatterns EAProofNativeSyntaxTyping.
Unset Implicit Arguments.

Definition eann_fixed_literal tree := eap_literal (word_code (tree_bits tree)).
Definition eann_fixed_value M tree value :=
  eaa_index_value M (N.to_nat (word_code (tree_bits tree))) value.

Section FixedSyntax.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eann_fixed_denote rho tree value :
  er_term_denote M rho (eann_fixed_literal tree) value <-> eann_fixed_value M tree value.
Proof. apply eana_literal_denote; exact HM. Qed.

Lemma eann_fixed_total tree : exists value, eann_fixed_value M tree value.
Proof. apply eaa_index_value_total; exact HM. Qed.

Theorem eann_fixed_term_typed t code : term_wf TH t = true ->
  eann_fixed_value M (enc_term t) code -> eas_h_typed M true code.
Proof.
  intros Ht Hcode. pose (rho := fun _ : nat => code).
  apply (proj1 (eas_h_typed_denote M classic HM rho true (eann_fixed_literal (enc_term t)) code
    (proj2 (eann_fixed_denote rho (enc_term t) code) Hcode))).
  apply (enfs_closed_valid M classic HM rho).
  - apply eap_h_diagram_scoped, eap_literal_scoped.
  - apply delta0b_correct. split; [apply eap_h_diagram_language, eap_literal_language|apply eap_h_diagram_bounded].
  - apply (proj2 (@eap_h_term_correct (fun _ => 0%N) (eann_fixed_literal (enc_term t)))).
    exists t. split; [exact Ht|apply eap_literal_denote].
Qed.

Theorem eann_fixed_formula_typed p code : formula_wf TH p = true ->
  eann_fixed_value M (enc_formula p) code -> eas_h_typed M false code.
Proof.
  intros Hp Hcode. pose (rho := fun _ : nat => code).
  apply (proj1 (eas_h_typed_denote M classic HM rho false (eann_fixed_literal (enc_formula p)) code
    (proj2 (eann_fixed_denote rho (enc_formula p) code) Hcode))).
  apply (enfs_closed_valid M classic HM rho).
  - apply eap_h_diagram_scoped, eap_literal_scoped.
  - apply delta0b_correct. split; [apply eap_h_diagram_language, eap_literal_language|apply eap_h_diagram_bounded].
  - apply (proj2 (@eap_h_formula_correct (fun _ => 0%N) (eann_fixed_literal (enc_formula p)))).
    exists p. split; [exact Hp|apply eap_literal_denote].
Qed.

Theorem eann_fixed_unary pattern t u a code :
  eap_pattern_tree (fun _ => t) (fun _ => 0%nat) pattern = u ->
  eann_fixed_value M t a -> eann_fixed_value M u code -> eas_unary_graph M pattern a code.
Proof.
  intros E Ha Hcode. pose (rho := fun _ : nat => code).
  apply (proj1 (eas_unary_graph_denote M classic HM rho pattern
    (eann_fixed_literal t) (eann_fixed_literal u) a code
    (proj2 (eann_fixed_denote rho t a) Ha) (proj2 (eann_fixed_denote rho u code) Hcode))).
  apply (enfs_closed_valid M classic HM rho).
  - apply eap_unary_scoped; apply eap_literal_scoped.
  - apply delta0b_correct. split; [apply eap_unary_language; apply eap_literal_language|apply eap_pattern_bounded].
  - apply (proj2 (@eap_unary_correct (fun _ => 0%N) pattern (eann_fixed_literal t)
      (eann_fixed_literal u) t (eap_literal_denote _ _))).
    rewrite E. apply eap_literal_denote.
Qed.

Theorem eann_fixed_binary pattern t u v a b code :
  eap_pattern_tree (fun i => match i with O => t | _ => u end) (fun _ => 0%nat) pattern = v ->
  eann_fixed_value M t a -> eann_fixed_value M u b -> eann_fixed_value M v code ->
  eas_binary_graph M pattern a b code.
Proof.
  intros E Ha Hb Hcode. pose (rho := fun _ : nat => code).
  apply (proj1 (eas_binary_graph_denote M classic HM rho pattern
    (eann_fixed_literal t) (eann_fixed_literal u) (eann_fixed_literal v) a b code
    (proj2 (eann_fixed_denote rho t a) Ha) (proj2 (eann_fixed_denote rho u b) Hb)
    (proj2 (eann_fixed_denote rho v code) Hcode))).
  apply (enfs_closed_valid M classic HM rho).
  - apply eap_binary_scoped; apply eap_literal_scoped.
  - apply delta0b_correct. split; [apply eap_binary_language; apply eap_literal_language|apply eap_pattern_bounded].
  - apply (proj2 (@eap_binary_correct (fun _ => 0%N) pattern (eann_fixed_literal t)
      (eann_fixed_literal u) (eann_fixed_literal v) t u
      (eap_literal_denote _ _) (eap_literal_denote _ _))).
    rewrite E. apply eap_literal_denote.
Qed.

Theorem eann_fixed_variable k n code : eaa_index_value M k n ->
  eann_fixed_value M (enc_term (Var k)) code -> eas_var_graph M n code.
Proof.
  intros Hn Hcode. pose (rho := fun _ : nat => code).
  assert (Hn' : er_term_denote M rho (eap_literal (N.of_nat k)) n).
  { apply (proj2 (eana_literal_denote M HM rho _ n)). now rewrite Nat2N.id. }
  apply (proj1 (eas_var_graph_denote M classic HM rho (eap_literal (N.of_nat k))
    (eann_fixed_literal (enc_term (Var k))) n code Hn'
    (proj2 (eann_fixed_denote rho _ code) Hcode))).
  apply (enfs_closed_valid M classic HM rho).
  - apply eap_h_var_scoped; apply eap_literal_scoped.
  - apply delta0b_correct. split; [apply eap_h_var_language; apply eap_literal_language|apply eap_pattern_bounded].
  - apply (proj2 (@eap_h_var_correct (fun _ => 0%N) (eap_literal (N.of_nat k))
      (eann_fixed_literal (enc_term (Var k))) k (eap_literal_denote _ _))).
    apply eap_literal_denote.
Qed.

End FixedSyntax.
Print Assumptions eann_fixed_term_typed.
Print Assumptions eann_fixed_formula_typed.
Print Assumptions eann_fixed_unary.
Print Assumptions eann_fixed_binary.
Print Assumptions eann_fixed_variable.
