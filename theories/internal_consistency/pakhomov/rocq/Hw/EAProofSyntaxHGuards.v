(** Compositional language and scope guards for the frozen H syntax diagrams.
    These proofs avoid reducing the expanded nested atom tableaux. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxV1 EAProofSyntaxAtoms EAProofSyntaxTable EAProofSyntaxPatterns
  EAProofSyntaxHConstructors EAProofSyntaxH.
Unset Implicit Arguments.

Lemma eap_pos_step_scoped k n c m d :
  scoped_term k n = true -> scoped_term k c = true ->
  scoped_term k m = true -> scoped_term k d = true ->
  scoped k (eap_pos_step_formula n c m d) = true.
Proof.
  intros Hn Hc Hm Hd. unfold eap_pos_step_formula, And, Or, le, one, zero, add, succ.
  cbn [scoped scoped_term].
  rewrite !eap_concat_scoped by (auto; apply eap_small_scoped).
  now rewrite Hn, Hm.
Qed.

Lemma eap_pos_trace_edge_scoped k A C w B i :
  scoped_term k A = true -> scoped_term k C = true ->
  scoped_term k w = true -> scoped_term k B = true -> scoped_term k i = true ->
  scoped k (eap_pos_trace_edge A C w B i) = true.
Proof.
  intros HA HC Hw HB Hi. unfold eap_pos_trace_edge.
  repeat (apply bounded_exists_scoped; [now repeat rewrite arithmetic_scoped_lift|]).
  unfold And; cbn [scoped].
  repeat rewrite field_formula_scoped by
    (unfold eap_lift4, succ; cbn; repeat rewrite arithmetic_scoped_lift; auto).
  rewrite eap_pos_step_scoped by reflexivity. reflexivity.
Qed.

Lemma eap_pos_trace_scoped scope A C w B k n c :
  scoped_term scope A = true -> scoped_term scope C = true ->
  scoped_term scope w = true -> scoped_term scope B = true ->
  scoped_term scope k = true -> scoped_term scope n = true -> scoped_term scope c = true ->
  scoped scope (eap_pos_trace_formula A C w B k n c) = true.
Proof.
  intros HA HC Hw HB Hk Hn Hc. unfold eap_pos_trace_formula, And; cbn [scoped].
  repeat rewrite field_formula_scoped by (auto; reflexivity).
  rewrite bounded_forall_scoped; [reflexivity|exact Hk|].
  cbn [scoped]. rewrite eap_pos_trace_edge_scoped by
    (rewrite ?arithmetic_scoped_lift; auto).
  unfold le, succ; cbn. now rewrite arithmetic_scoped_lift, Hk.
Qed.

Lemma eap_pos_bits_scoped k n c : scoped_term k n = true -> scoped_term k c = true ->
  scoped k (eap_pos_bits_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_pos_bits_formula.
  apply bounded_exists_scoped; [exact Hn|].
  repeat (apply bounded_exists_scoped; [unfold eap_pos_capacity, eap_pos_width,
    exp2, mul, succ, add; repeat rewrite arithmetic_scoped_lift; cbn; now rewrite Hn, Hc|]).
  apply eap_pos_trace_scoped; try reflexivity; repeat rewrite arithmetic_scoped_lift;
    unfold eap_pos_width, succ, add; cbn; now rewrite ?Hn, ?Hc.
Qed.

Lemma eap_atom_scoped k n c : scoped_term k n = true -> scoped_term k c = true ->
  scoped k (eap_atom_formula n c) = true.
Proof.
  intros Hn Hc. unfold eap_atom_formula, Or, And; cbn [scoped].
  rewrite bounded_exists_scoped; [|exact Hc|].
  - cbn. rewrite Hn, Hc. reflexivity.
  - cbn [scoped]. rewrite eap_pos_bits_scoped by (rewrite ?arithmetic_scoped_lift; auto).
    rewrite eap_concat_scoped by (rewrite ?arithmetic_scoped_lift; auto; apply eap_small_scoped).
    reflexivity.
Qed.

Theorem eap_pattern_scoped p k codes naturals c :
  (forall i, scoped_term k (codes i) = true) ->
  (forall i, scoped_term k (naturals i) = true) -> scoped_term k c = true ->
  scoped k (eap_pattern_formula p codes naturals c) = true.
Proof.
  revert k codes naturals c. induction p as [i|i|t|p IHp q IHq];
    intros k codes naturals c HC HN Hc; cbn [eap_pattern_formula].
  - cbn. now rewrite Hc, HC.
  - apply eap_atom_scoped; auto.
  - cbn [scoped]. now rewrite Hc, eap_literal_scoped.
  - apply bounded_exists_scoped; [exact Hc|].
    apply bounded_exists_scoped; [now rewrite arithmetic_scoped_lift|].
    unfold And; cbn [scoped]. rewrite eap_fork_scoped by
      (repeat rewrite arithmetic_scoped_lift; auto).
    rewrite IHp, IHq; try reflexivity; intro i; unfold eap_lift_slots;
      repeat rewrite arithmetic_scoped_lift; auto.
Qed.

Lemma eap_unary_language p a c : term_wf TEA a = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_unary_formula p a c) = true.
Proof. intros Ha Hc. apply eap_pattern_language; auto. Qed.
Lemma eap_binary_language p a b c : term_wf TEA a = true -> term_wf TEA b = true ->
  term_wf TEA c = true -> formula_wf TEA (eap_binary_formula p a b c) = true.
Proof. intros Ha Hb Hc. apply eap_pattern_language; auto. intros [|i]; assumption. Qed.
Lemma eap_h_var_language n c : term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_var_formula n c) = true.
Proof. intros Hn Hc. apply eap_pattern_language; auto. Qed.
Lemma eap_unary_scoped p k a c : scoped_term k a = true -> scoped_term k c = true ->
  scoped k (eap_unary_formula p a c) = true.
Proof. intros Ha Hc. apply eap_pattern_scoped; auto. Qed.
Lemma eap_binary_scoped p k a b c : scoped_term k a = true -> scoped_term k b = true ->
  scoped_term k c = true -> scoped k (eap_binary_formula p a b c) = true.
Proof. intros Ha Hb Hc. apply eap_pattern_scoped; auto. intros [|i]; assumption. Qed.
Lemma eap_h_var_scoped k n c : scoped_term k n = true -> scoped_term k c = true ->
  scoped k (eap_h_var_formula n c) = true.
Proof. intros Hn Hc. apply eap_pattern_scoped; auto. Qed.

Lemma eap_h_child_language table a c : term_wf TEA table = true -> term_wf TEA a = true ->
  term_wf TEA c = true -> formula_wf TEA (eap_h_child_formula table a c) = true.
Proof. intros Ht Ha Hc. unfold eap_h_child_formula, And, le; cbn [formula_wf].
  rewrite eap_selected_language by assumption. cbn. now rewrite Hc, Ha. Qed.
Lemma eap_h_child_scoped k table a c : scoped_term k table = true -> scoped_term k a = true ->
  scoped_term k c = true -> scoped k (eap_h_child_formula table a c) = true.
Proof. intros Ht Ha Hc. unfold eap_h_child_formula, And, le; cbn [scoped].
  rewrite eap_selected_scoped by assumption. cbn. now rewrite Hc, Ha. Qed.

Lemma eap_h_unary_case_language p table c : term_wf TEA table = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_unary_case p table c) = true.
Proof.
  intros Ht Hc. apply bounded_exists_language; [exact Hc|].
  unfold And; cbn [formula_wf]. rewrite eap_h_child_language, eap_unary_language;
    repeat rewrite term_wf_ren; auto.
Qed.
Lemma eap_h_unary_case_scoped p k table c : scoped_term k table = true -> scoped_term k c = true ->
  scoped k (eap_h_unary_case p table c) = true.
Proof.
  intros Ht Hc. apply bounded_exists_scoped; [exact Hc|].
  unfold And; cbn [scoped]. rewrite eap_h_child_scoped, eap_unary_scoped;
    repeat rewrite arithmetic_scoped_lift; auto.
Qed.
Lemma eap_h_binary_case_language p table c : term_wf TEA table = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_binary_case p table c) = true.
Proof.
  intros Ht Hc. apply bounded_exists_language; [exact Hc|].
  apply bounded_exists_language; [now rewrite term_wf_ren|].
  unfold And; cbn [formula_wf]. rewrite !eap_h_child_language, eap_binary_language;
    repeat rewrite term_wf_ren; auto.
Qed.
Lemma eap_h_binary_case_scoped p k table c : scoped_term k table = true -> scoped_term k c = true ->
  scoped k (eap_h_binary_case p table c) = true.
Proof.
  intros Ht Hc. apply bounded_exists_scoped; [exact Hc|].
  apply bounded_exists_scoped; [now rewrite arithmetic_scoped_lift|].
  unfold And; cbn [scoped]. rewrite !eap_h_child_scoped, eap_binary_scoped;
    repeat rewrite arithmetic_scoped_lift; auto.
Qed.

Lemma eap_h_term_step_language table c : term_wf TEA table = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_term_step_formula table c) = true.
Proof.
  intros Ht Hc. unfold eap_h_term_step_formula, Or; cbn [formula_wf].
  rewrite eap_h_unary_case_language by assumption.
  rewrite bounded_exists_language; [reflexivity|exact Hc|].
  apply eap_h_var_language; [reflexivity|now rewrite term_wf_ren].
Qed.
Lemma eap_h_term_step_scoped k table c : scoped_term k table = true -> scoped_term k c = true ->
  scoped k (eap_h_term_step_formula table c) = true.
Proof.
  intros Ht Hc. unfold eap_h_term_step_formula, Or; cbn [scoped].
  rewrite eap_h_unary_case_scoped by assumption.
  rewrite bounded_exists_scoped; [reflexivity|exact Hc|].
  apply eap_h_var_scoped; [reflexivity|now rewrite arithmetic_scoped_lift].
Qed.
Lemma eap_h_formula_step_language terms formulas c :
  term_wf TEA terms = true -> term_wf TEA formulas = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_formula_step_formula terms formulas c) = true.
Proof. intros Ht Hf Hc. unfold eap_h_formula_step_formula, Or; cbn [formula_wf].
  rewrite !eap_h_binary_case_language, !eap_h_unary_case_language; auto. Qed.
Lemma eap_h_formula_step_scoped k terms formulas c :
  scoped_term k terms = true -> scoped_term k formulas = true -> scoped_term k c = true ->
  scoped k (eap_h_formula_step_formula terms formulas c) = true.
Proof. intros Ht Hf Hc. unfold eap_h_formula_step_formula, Or; cbn [scoped].
  rewrite !eap_h_binary_case_scoped, !eap_h_unary_case_scoped; auto. Qed.

Theorem eap_h_diagram_language root c : term_wf TEA c = true ->
  formula_wf TEA (eap_h_diagram_formula root c) = true.
Proof.
  intro Hc. unfold eap_h_diagram_formula.
  apply bounded_exists_language; [exact Hc|].
  apply bounded_exists_language; [now rewrite term_wf_ren|].
  unfold And; cbn [formula_wf]. rewrite eap_selected_language by
    (destruct root; repeat rewrite term_wf_ren; auto).
  rewrite !bounded_forall_language; try (now repeat rewrite term_wf_ren).
Qed.
Theorem eap_h_diagram_scoped root k c : scoped_term k c = true ->
  scoped k (eap_h_diagram_formula root c) = true.
Proof.
  intro Hc. unfold eap_h_diagram_formula.
  apply bounded_exists_scoped; [exact Hc|].
  apply bounded_exists_scoped; [now rewrite arithmetic_scoped_lift|].
  unfold And; cbn [scoped]. rewrite eap_selected_scoped by
    (destruct root; repeat rewrite arithmetic_scoped_lift; auto).
  rewrite !bounded_forall_scoped; try (now repeat rewrite arithmetic_scoped_lift).
Qed.

Print Assumptions eap_atom_scoped.
Print Assumptions eap_pattern_scoped.
Print Assumptions eap_h_diagram_language.
Print Assumptions eap_h_diagram_scoped.
