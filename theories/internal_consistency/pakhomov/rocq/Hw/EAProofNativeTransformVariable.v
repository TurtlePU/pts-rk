(** Native meaning of the literal lifting, cutoff-renaming and subst0
    variable clauses.  No H-language guard is added to replacement codes. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EARelationalSemantics
  EARelationalModelLaws EARelationalValueHelpers EANativeCodingSyntax EANativeEvalTactics
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxTransformConstructors
  EAProofSyntaxTransformTables EAProofSyntaxTransformTermInstances EAProofSyntaxTransformSubstitution
  EAProofNativeSyntaxPatterns EAProofNativeTransformValues EAProofNativeTransformGraph.
Import ListNotations.
Unset Implicit Arguments.

Definition eant_rename_variable M d n o :=
  (~er_order M d n /\ eas_var_graph M n o) \/
  (er_order M d n /\ exists sn, er_successor M n sn /\ eas_var_graph M sn o).
Definition eant_substitution_variable M r d n o :=
  (~er_order M d n /\ eas_var_graph M n o) \/
  (er_equality M n d /\ eant_lift_graph M d r o) \/
  exists j, er_order M j n /\ er_successor M j n /\ er_order M d j /\ eas_var_graph M j o.

Section NativeVariables.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eant_var_template_denote rho tn to n o : er_term_denote M rho tn n -> er_term_denote M rho to o ->
  (er_formula_denote M rho (eapt_pform eap_var_pattern zero zero tn to) <-> eas_var_graph M n o).
Proof. exact (eas_var_graph_denote M classic HM rho tn to n o). Qed.
Lemma eant_var_graph_proper n n' c c' : er_equality M n n' -> er_equality M c c' ->
  (eas_var_graph M n c <-> eas_var_graph M n' c').
Proof.
  intros En Ec. unfold eas_var_graph. apply er_formula_valuation_proper; [exact A|].
  intros [|[|i]]; assumption || apply er_eq_refl, A.
Qed.

Theorem eant_lift_variable_denote r d n o :
  eant_variable M eapt_lift_variable r d n o <->
  exists nd, er_addition M n d nd /\ eas_var_graph M nd o.
Proof.
  destruct (er_binary_total M A 0 n d) as [nd Hnd]. unfold eant_variable, eapt_lift_variable.
  rewrite (eant_var_template_denote (eant_values M r d n o) (add (Var 1) (Var 2)) (Var 0) nd o
    ltac:(enc_eval A) ltac:(enc_eval A)). split.
  - intro H. exists nd. auto.
  - intros [nd' [Hnd' H]]. exact (proj2 (eant_var_graph_proper nd nd' o o
      (er_binary_unique M A 0 n d nd nd' Hnd Hnd') (er_eq_refl M A o)) H).
Qed.

Theorem eant_rename_variable_denote r d n o :
  eant_variable M eapt_rename_variable r d n o <-> eant_rename_variable M d n o.
Proof.
  destruct (er_unary_total M A 0 n) as [sn Hsn]. unfold eant_variable, eapt_rename_variable.
  rewrite (er_or_denote M classic), !(er_and_denote M classic).
  change (((~er_formula_denote M (eant_values M r d n o) (le (Var 2) (Var 1))) /\
    er_formula_denote M (eant_values M r d n o) (eapt_pform eap_var_pattern zero zero (Var 1) (Var 0))) \/
    (er_formula_denote M (eant_values M r d n o) (le (Var 2) (Var 1)) /\
    er_formula_denote M (eant_values M r d n o) (eapt_pform eap_var_pattern zero zero (succ (Var 1)) (Var 0))) <->
    eant_rename_variable M d n o).
  rewrite (er_le_values M A (eant_values M r d n o) (Var 2) (Var 1) d n ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_var_template_denote (eant_values M r d n o) (Var 1) (Var 0) n o ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_var_template_denote (eant_values M r d n o) (succ (Var 1)) (Var 0) sn o ltac:(enc_eval A) ltac:(enc_eval A)).
  unfold eant_rename_variable. split.
  - intros [H|[Hdn H]]; [now left|right]. split; [exact Hdn|]. exists sn. auto.
  - intros [H|[Hdn [sn' [Hsn' H]]]]; [now left|right]. split; [exact Hdn|].
    exact (proj2 (eant_var_graph_proper sn sn' o o
      (er_unary_unique M A 0 n sn sn' Hsn Hsn') (er_eq_refl M A o)) H).
Qed.

Lemma eant_subst_above_denote r d n o : er_formula_denote M (eant_values M r d n o)
    (bounded_exists (Var 1)
      (And (Eq (Var 2) (succ (Var 0)))
        (And (le (Var 3) (Var 0)) (eapt_pform eap_var_pattern zero zero (Var 0) (Var 1))))) <->
  exists j, er_order M j n /\ er_successor M j n /\ er_order M d j /\ eas_var_graph M j o.
Proof.
  rewrite (enc_bounded_exists_denote M classic A (eant_values M r d n o) (Var 1) _ n ltac:(enc_eval A)).
  assert (E : forall j, er_formula_denote M (er_extend M j (eant_values M r d n o))
    (And (Eq (Var 2) (succ (Var 0)))
      (And (le (Var 3) (Var 0)) (eapt_pform eap_var_pattern zero zero (Var 0) (Var 1)))) <->
    er_successor M j n /\ er_order M d j /\ eas_var_graph M j o).
  { intro j. rewrite !(er_and_denote M classic),
      (enc_eq_value M A (er_extend M j (eant_values M r d n o)) (Var 2) (succ (Var 0)) n ltac:(enc_eval A)),
      (erv_unary M A (er_extend M j (eant_values M r d n o)) 0 (Var 0) j n ltac:(enc_eval A)),
      (er_le_values M A (er_extend M j (eant_values M r d n o)) (Var 3) (Var 0) d j ltac:(enc_eval A) ltac:(enc_eval A)),
      (eant_var_template_denote (er_extend M j (eant_values M r d n o)) (Var 0) (Var 1) j o ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
  setoid_rewrite E. reflexivity.
Qed.

Theorem eant_subst_variable_denote r d n o :
  eant_variable M eapt_subst_variable r d n o <-> eant_substitution_variable M r d n o.
Proof.
  unfold eant_variable, eapt_subst_variable.
  rewrite !(er_or_denote M classic), !(er_and_denote M classic), (eant_subst_above_denote r d n o).
  change (((~er_formula_denote M (eant_values M r d n o) (le (Var 2) (Var 1))) /\
      er_formula_denote M (eant_values M r d n o) (eapt_pform eap_var_pattern zero zero (Var 1) (Var 0))) \/
    (er_formula_denote M (eant_values M r d n o) (Eq (Var 1) (Var 2)) /\
      er_formula_denote M (eant_values M r d n o) (eapt_lift_term_formula (Var 2) (Var 3) (Var 0))) \/
    (exists j, er_order M j n /\ er_successor M j n /\ er_order M d j /\ eas_var_graph M j o) <->
      eant_substitution_variable M r d n o).
  rewrite (er_le_values M A (eant_values M r d n o) (Var 2) (Var 1) d n ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_var_template_denote (eant_values M r d n o) (Var 1) (Var 0) n o ltac:(enc_eval A) ltac:(enc_eval A)),
    (er_eq_values M A (eant_values M r d n o) (Var 1) (Var 2) n d ltac:(enc_eval A) ltac:(enc_eval A)),
    (eant_lift_graph_denote M classic HM (eant_values M r d n o) (Var 2) (Var 3) (Var 0) d r o
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity.
Qed.

End NativeVariables.
Print Assumptions eant_lift_variable_denote.
Print Assumptions eant_rename_variable_denote.
Print Assumptions eant_subst_variable_denote.
