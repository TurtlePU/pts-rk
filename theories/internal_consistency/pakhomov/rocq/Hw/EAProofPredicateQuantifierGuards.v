(** Small compositional guards for quantifier-axiom graphs.  The exact
    frozen formulas are unchanged; no expanded tableau reduction is used. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EAProofSyntaxPatterns EAProofSyntaxH EAProofSyntaxHGuards
  EAProofSyntaxTransformTermGuards EAProofSyntaxTransformFormulaGuards
  EAProofSyntaxTransformRenaming EAProofSyntaxTransformSubstitution EAProofSyntaxTransformScoped
  EAProofPredicateHilbertBindings EAProofPredicateQuantifierAxioms.
Unset Implicit Arguments.

Lemma eapq_ren_language cutoff source output : term_wf TEA cutoff = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  formula_wf TEA (eapt_ren_formula cutoff source output) = true.
Proof. intros Hc Hs Ho. exact (proj1 (proj1 (delta0b_correct TEA _)
  (eapt_ren_formula_delta0 cutoff source output Hc Hs Ho))). Qed.
Lemma eapq_subst_language replacement source output : term_wf TEA replacement = true ->
  term_wf TEA source = true -> term_wf TEA output = true ->
  formula_wf TEA (eapt_subst0_formula replacement source output) = true.
Proof. intros Hr Hs Ho. exact (proj1 (proj1 (delta0b_correct TEA _)
  (eapt_subst0_delta0 replacement source output Hr Hs Ho))). Qed.

Local Ltac eapq_language := repeat first
  [assumption
  | match goal with
    | |- formula_wf TEA (eapt_ren_formula _ _ _) = true => apply eapq_ren_language
    | |- formula_wf TEA (eapt_subst0_formula _ _ _) = true => apply eapq_subst_language
    | |- formula_wf TEA (eap_h_formula_graph _) = true => apply eap_h_diagram_language
    | |- formula_wf TEA (eap_pattern_formula _ _ _ _) = true => apply eap_pattern_language
    | |- formula_wf TEA (And _ _) = true => apply eapt_and_language
    | |- forall i, term_wf TEA _ = true => intros [|[|i]]
    end
  | progress rewrite ?eph_lift_language, ?term_wf_ren
  | progress cbn [term_wf eapq_two eapq_three zero add fn0_ok fn2_ok]
  | match goal with |- _ && _ = true => apply andb_true_iff; split end
  | reflexivity].

Lemma eap_vacuous_matrix_language tag claim pv pr : term_wf TEA tag = true ->
  term_wf TEA claim = true -> term_wf TEA pv = true -> term_wf TEA pr = true ->
  formula_wf TEA (eap_vacuous_matrix tag claim pv pr) = true.
Proof. intros. unfold eap_vacuous_matrix. eapq_language. Qed.
Lemma eap_instantiate_matrix_language tag claim pv tv ps : term_wf TEA tag = true ->
  term_wf TEA claim = true -> term_wf TEA pv = true -> term_wf TEA tv = true ->
  term_wf TEA ps = true -> formula_wf TEA (eap_instantiate_matrix tag claim pv tv ps) = true.
Proof. intros. unfold eap_instantiate_matrix. eapq_language. Qed.

Theorem eap_vacuous_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_vacuous_axiom_formula tag claim) = true.
Proof. intros. apply eph_exists_language; [eapq_language|]. apply eap_vacuous_matrix_language; eapq_language. Qed.
Theorem eap_instantiate_axiom_language tag claim : term_wf TEA tag = true -> term_wf TEA claim = true ->
  formula_wf TEA (eap_instantiate_axiom_formula tag claim) = true.
Proof. intros. apply eph_exists_language; [eapq_language|]. apply eap_instantiate_matrix_language; eapq_language. Qed.

Local Ltac eapq_scope := repeat first
  [assumption
  | match goal with
    | |- scoped _ (eapt_ren_formula _ _ _) = true => apply eapt_ren_formula_scoped
    | |- scoped _ (eapt_subst0_formula _ _ _) = true => apply eapt_subst0_scoped
    | |- scoped _ (eap_h_formula_graph _) = true => apply eap_h_diagram_scoped
    | |- scoped _ (eap_pattern_formula _ _ _ _) = true => apply eap_pattern_scoped
    | |- scoped _ (And _ _) = true => apply eapt_and_scoped
    | |- forall i, scoped_term _ _ = true => intros [|[|i]]
    end
  | progress rewrite ?arithmetic_scoped_lift
  | progress cbn [scoped_term eph_lift eapq_two eapq_three zero add Nat.add]
  | match goal with |- _ && _ = true => apply andb_true_iff; split end
  | reflexivity
  | apply Nat.ltb_lt; lia].

Lemma eap_vacuous_matrix_scoped k tag claim pv pr : scoped_term k tag = true ->
  scoped_term k claim = true -> scoped_term k pv = true -> scoped_term k pr = true ->
  scoped k (eap_vacuous_matrix tag claim pv pr) = true.
Proof. intros. unfold eap_vacuous_matrix. eapq_scope. Qed.
Lemma eap_instantiate_matrix_scoped k tag claim pv tv ps : scoped_term k tag = true ->
  scoped_term k claim = true -> scoped_term k pv = true -> scoped_term k tv = true ->
  scoped_term k ps = true -> scoped k (eap_instantiate_matrix tag claim pv tv ps) = true.
Proof. intros. unfold eap_instantiate_matrix. eapq_scope. Qed.

Theorem eap_vacuous_axiom_scoped k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_vacuous_axiom_formula tag claim) = true.
Proof.
  intros. apply eph_exists_scoped; [eapq_scope|]. replace (k+2) with (S (S k)) by lia.
  apply eap_vacuous_matrix_scoped; eapq_scope.
Qed.
Theorem eap_instantiate_axiom_scoped k tag claim : scoped_term k tag = true -> scoped_term k claim = true ->
  scoped k (eap_instantiate_axiom_formula tag claim) = true.
Proof.
  intros. apply eph_exists_scoped; [eapq_scope|]. replace (k+3) with (S (S (S k))) by lia.
  apply eap_instantiate_matrix_scoped; eapq_scope.
Qed.

Print Assumptions eap_vacuous_axiom_language.
Print Assumptions eap_instantiate_axiom_language.
Print Assumptions eap_vacuous_axiom_scoped.
Print Assumptions eap_instantiate_axiom_scoped.
