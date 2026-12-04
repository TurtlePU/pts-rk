(** Compositional language and Delta0 guards for raw-term diagrams. *)
From Stdlib Require Import Bool.Bool.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas EAProofSyntaxTable
  EAProofSyntaxPatterns EAProofSyntaxTransformConstructors EAProofSyntaxTransformTables
  EAProofSyntaxTransformTerm.
Set Implicit Arguments.

Lemma eapt_and_language p q : formula_wf TEA p = true -> formula_wf TEA q = true ->
  formula_wf TEA (And p q) = true.
Proof. intros Hp Hq. cbn [And formula_wf]. now rewrite Hp, Hq. Qed.
Lemma eapt_or_language p q : formula_wf TEA p = true -> formula_wf TEA q = true ->
  formula_wf TEA (Or p q) = true.
Proof. intros Hp Hq. cbn [Or formula_wf]. now rewrite Hp, Hq. Qed.
Lemma eapt_imp_language p q : formula_wf TEA p = true -> formula_wf TEA q = true ->
  formula_wf TEA (Imp p q) = true.
Proof. intros Hp Hq. cbn [formula_wf]. now rewrite Hp, Hq. Qed.
Lemma eapt_not_language p : formula_wf TEA p = true -> formula_wf TEA (Not p) = true.
Proof. exact (fun H => H). Qed.
Lemma eapt_eq_language a b : term_wf TEA a = true -> term_wf TEA b = true ->
  formula_wf TEA (Eq a b) = true.
Proof. intros Ha Hb. cbn [formula_wf]. now rewrite Ha, Hb. Qed.
Lemma eapt_le_language a b : term_wf TEA a = true -> term_wf TEA b = true ->
  formula_wf TEA (le a b) = true.
Proof. intros Ha Hb. cbn [formula_wf le rel2_ok]. now rewrite Ha, Hb. Qed.

Lemma eapt_pform_language p a b f c : term_wf TEA a = true -> term_wf TEA b = true ->
  term_wf TEA f = true -> term_wf TEA c = true -> formula_wf TEA (eapt_pform p a b f c) = true.
Proof. intros Ha Hb Hf Hc. apply eap_pattern_language; [intros [|i]|intro i|]; assumption. Qed.
Lemma eapt_selected2_language table C x y : term_wf TEA table = true -> term_wf TEA C = true ->
  term_wf TEA x = true -> term_wf TEA y = true -> formula_wf TEA (eapt_selected2 table C x y) = true.
Proof. intros Ht HC Hx Hy. apply eap_selected_language; [exact Ht|].
  cbn [eapt_pair_term term_wf add mul succ fn1_ok fn2_ok]. now rewrite HC,Hx,Hy. Qed.

Local Ltac eapt_language := repeat first
  [assumption | reflexivity
  | match goal with
    | |- formula_wf TEA (eapt_pform _ _ _ _ _) = true => apply eapt_pform_language
    | |- formula_wf TEA (eapt_selected2 _ _ _ _) = true => apply eapt_selected2_language
    | |- formula_wf TEA (eapt_apply _ _ _ _ _) = true => apply eapt_apply_language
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
  | progress cbn [term_wf fn0_ok fn1_ok fn2_ok zero one succ exp2 add mul eapt_square_term]
  | match goal with |- _ && _ = true => apply andb_true_iff; split end].

Theorem eapt_term_step_language R r d table C x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA table = true ->
  term_wf TEA C = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_term_step_formula R r d table C x y) = true.
Proof.
  intros. unfold eapt_term_step_formula, eapt_term_var_case, eapt_term_const_case,
    eapt_term_unary_case, eapt_term_binary_case. eapt_language.
Qed.

Theorem eapt_term_graph_language R r d x y : formula_wf TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  formula_wf TEA (eapt_term_graph R r d x y) = true.
Proof.
  intros. unfold eapt_term_graph. repeat first
    [match goal with |- formula_wf TEA (eapt_term_step_formula _ _ _ _ _ _ _) = true =>
       apply eapt_term_step_language end | progress eapt_language].
Qed.

Theorem eapt_term_graph_delta0 R r d x y : delta0b TEA R = true ->
  term_wf TEA r = true -> term_wf TEA d = true -> term_wf TEA x = true -> term_wf TEA y = true ->
  delta0b TEA (eapt_term_graph R r d x y) = true.
Proof.
  intros HR Hr Hd Hx Hy. apply delta0b_correct in HR as [WR BR]. apply delta0b_correct. split.
  - now apply eapt_term_graph_language.
  - now apply eapt_term_graph_bounded.
Qed.

Print Assumptions eapt_term_graph_delta0.
