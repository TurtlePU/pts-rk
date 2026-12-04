(** Compositional recognizer guards for the binder-aware diagrams. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAProofSyntaxTable
  EAProofSyntaxPatterns EAProofSyntaxHConstructors EAProofSyntaxH
  EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables EAProofSyntaxTransformTerm
  EAProofSyntaxTransformTermGuards EAProofSyntaxTransformFormula.
Set Implicit Arguments.

Lemma eapt_selected3_language table C d x y : term_wf TEA table = true -> term_wf TEA C = true ->
  term_wf TEA d = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_selected3 table C d x y) = true.
Proof. intros Ht HC Hd Hx Hy. apply eap_selected_language; [exact Ht|].
  cbn [eapt_triple_term eapt_pair_term term_wf add mul succ fn1_ok fn2_ok]. now rewrite HC,Hd,Hx,Hy. Qed.
Lemma eapt_h_unary_language p a c : term_wf TEA a = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_unary_formula p a c) = true.
Proof. intros Ha Hc. apply eap_pattern_language; intros; assumption || reflexivity. Qed.
Lemma eapt_h_binary_language p a b c : term_wf TEA a = true -> term_wf TEA b = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_binary_formula p a b c) = true.
Proof. intros Ha Hb Hc. apply eap_pattern_language; [intros [|i]|intro i|]; assumption || reflexivity. Qed.
Lemma eapt_h_var_language n c : term_wf TEA n = true -> term_wf TEA c = true ->
  formula_wf TEA (eap_h_var_formula n c) = true.
Proof. intros Hn Hc. apply eap_pattern_language; intros; assumption || reflexivity. Qed.

Local Ltac eapt_formula_language := repeat first
  [assumption | reflexivity
  | match goal with
    | |- formula_wf TEA (eapt_pform _ _ _ _ _) = true => apply eapt_pform_language
    | |- formula_wf TEA (eapt_selected2 _ _ _ _) = true => apply eapt_selected2_language
    | |- formula_wf TEA (eapt_selected3 _ _ _ _ _) = true => apply eapt_selected3_language
    | |- formula_wf TEA (eap_selected_formula _ _) = true => apply eap_selected_language
    | |- formula_wf TEA (eap_unary_formula _ _ _) = true => apply eapt_h_unary_language
    | |- formula_wf TEA (eap_binary_formula _ _ _ _) = true => apply eapt_h_binary_language
    | |- formula_wf TEA (eap_h_var_formula _ _) = true => apply eapt_h_var_language
    | |- formula_wf TEA (eapt_term_graph _ _ _ _ _) = true => apply eapt_term_graph_language
    | |- formula_wf TEA (eapt_exists _ _ _) = true => apply eapt_exists_language
    | |- formula_wf TEA (bounded_exists _ _) = true => apply bounded_exists_language
    | |- formula_wf TEA (bounded_forall _ _) = true => apply bounded_forall_language
    | |- formula_wf TEA (And _ _) = true => apply eapt_and_language
    | |- formula_wf TEA (Or _ _) = true => apply eapt_or_language
    | |- formula_wf TEA (Imp _ _) = true => apply eapt_imp_language
    | |- formula_wf TEA (Not _) = true => apply eapt_not_language
    | |- formula_wf TEA (Eq _ _) = true => apply eapt_eq_language
    | |- formula_wf TEA (le _ _) = true => apply eapt_le_language
    end
  | progress rewrite ?eapt_lift_language, ?term_wf_ren
  | progress cbn [term_wf fn0_ok fn1_ok fn2_ok zero one succ exp2 add mul eapt_square_term eapt_cube_term]
  | match goal with |- _ && _ = true => apply andb_true_iff; split end].

Theorem eapt_h_formula_language source : term_wf TEA source = true ->
  formula_wf TEA (eap_h_formula_graph source) = true.
Proof.
  intro H. unfold eap_h_formula_graph, eap_h_diagram_formula, eap_h_term_step_formula,
    eap_h_formula_step_formula, eap_h_unary_case, eap_h_binary_case, eap_h_child_formula.
  eapt_formula_language.
Qed.
Theorem eapt_h_formula_delta0 source : term_wf TEA source = true ->
  delta0b TEA (eap_h_formula_graph source) = true.
Proof. intro H. apply delta0b_correct. split; [now apply eapt_h_formula_language|apply eap_h_diagram_bounded]. Qed.

Lemma eapt_formula_child_language terms R r d table C x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA table = true ->
  term_wf TEA C = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_formula_child terms R r d table C x y) = true.
Proof. intros. destruct terms; cbn [eapt_formula_child]; eapt_formula_language. Qed.
Lemma eapt_formula_binary_language terms p R r d table C x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA table = true ->
  term_wf TEA C = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_formula_binary_case terms p R r d table C x y) = true.
Proof.
  intros. unfold eapt_formula_binary_case. repeat first
    [match goal with |- formula_wf TEA (eapt_formula_child _ _ _ _ _ _ _ _) = true =>
       apply eapt_formula_child_language end|progress eapt_formula_language].
Qed.
Lemma eapt_formula_unary_language binder p table C d x y :
  term_wf TEA table = true -> term_wf TEA C = true -> term_wf TEA d = true ->
  term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_formula_unary_case binder p table C d x y) = true.
Proof. intros. unfold eapt_formula_unary_case. destruct binder;
  cbn [eapt_next_depth]; eapt_formula_language. Qed.
Lemma eapt_formula_step_language R r d table C x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA table = true ->
  term_wf TEA C = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_formula_step_formula R r d table C x y) = true.
Proof.
  intros. unfold eapt_formula_step_formula. repeat first
    [match goal with
     | |- formula_wf TEA (eapt_formula_binary_case _ _ _ _ _ _ _ _ _) = true => apply eapt_formula_binary_language
     | |- formula_wf TEA (eapt_formula_unary_case _ _ _ _ _ _ _) = true => apply eapt_formula_unary_language
     end|progress eapt_formula_language].
Qed.
Lemma eapt_formula_diagram_language R r d x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_formula_diagram_formula R r d x y) = true.
Proof.
  intros. unfold eapt_formula_diagram_formula. repeat first
    [match goal with |- formula_wf TEA (eapt_formula_step_formula _ _ _ _ _ _ _) = true =>
       apply eapt_formula_step_language end|progress eapt_formula_language].
Qed.
Theorem eapt_formula_graph_delta0 R r d x y : delta0b TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  delta0b TEA (eapt_formula_graph R r d x y) = true.
Proof.
  intros HR Hr Hd Hx Hy. apply delta0b_correct in HR as [WR BR]. apply delta0b_correct. split.
  - apply eapt_and_language; [now apply eapt_h_formula_language|now apply eapt_formula_diagram_language].
  - now apply eapt_formula_graph_bounded.
Qed.

Print Assumptions eapt_h_formula_delta0.
Print Assumptions eapt_formula_graph_delta0.
