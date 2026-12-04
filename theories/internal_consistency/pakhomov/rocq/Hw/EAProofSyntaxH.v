(** Literal bounded diagrams for exactly the H term/formula signature.
    No variable-scope or closedness guard is imposed on encoded formulas. *)
From Stdlib Require Import Bool.Bool NArith.NArith Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxV1
  EAProofSyntaxAtoms EAProofSyntaxAtomsCorrect EAProofSyntaxTable
  EAProofSyntaxPatterns EAProofSyntaxPatternSemantics EAProofSyntaxHConstructors.
Set Implicit Arguments.
Open Scope N_scope.

Definition eap_h_child_formula table a c :=
  And (Not (le c a)) (eap_selected_formula table a).
Definition eap_h_unary_case p table c :=
  bounded_exists c
    (And (eap_h_child_formula (ren_term S table) (Var 0) (ren_term S c))
      (eap_unary_formula p (Var 0) (ren_term S c))).
Definition eap_h_binary_case p table c :=
  bounded_exists c (bounded_exists (ren_term S c)
    (And (eap_h_child_formula (ren_term S (ren_term S table)) (Var 1) (ren_term S (ren_term S c)))
      (And (eap_h_child_formula (ren_term S (ren_term S table)) (Var 0) (ren_term S (ren_term S c)))
        (eap_binary_formula p (Var 1) (Var 0) (ren_term S (ren_term S c)))))).

Definition eap_h_term_step_formula table c :=
  Or (bounded_exists c (eap_h_var_formula (Var 0) (ren_term S c)))
    (eap_h_unary_case eap_vh_pattern table c).
Definition eap_h_formula_step_formula terms formulas c :=
  Or (eap_h_binary_case eap_eq_pattern terms c)
    (Or (eap_h_binary_case eap_mem_pattern terms c)
      (Or (eap_h_binary_case eap_imp_pattern formulas c)
        (Or (eap_h_unary_case eap_not_pattern formulas c)
          (eap_h_unary_case eap_all_pattern formulas c)))).

Definition eap_h_diagram_formula (term_root : bool) c :=
  bounded_exists (exp2 (succ c))
    (bounded_exists (ren_term S (exp2 (succ c)))
      (And (eap_selected_formula (if term_root then Var 1 else Var 0) (ren_term S (ren_term S c)))
        (And
          (bounded_forall (ren_term S (ren_term S c))
            (Imp (eap_selected_formula (Var 2) (Var 0))
              (eap_h_term_step_formula (Var 2) (Var 0))))
          (bounded_forall (ren_term S (ren_term S c))
            (Imp (eap_selected_formula (Var 1) (Var 0))
              (eap_h_formula_step_formula (Var 2) (Var 1) (Var 0))))))).
Definition eap_h_term_graph := eap_h_diagram_formula true.
Definition eap_h_formula_graph := eap_h_diagram_formula false.

Lemma eap_h_child_bounded table a c : bounded (eap_h_child_formula table a c).
Proof. apply arithmetic_bounded_and; [apply B_Not, B_Rel2 | apply eap_selected_bounded]. Qed.
Lemma eap_h_unary_case_bounded p table c : bounded (eap_h_unary_case p table c).
Proof. apply bounded_exists_bounded, arithmetic_bounded_and;
  [apply eap_h_child_bounded | apply eap_pattern_bounded]. Qed.
Lemma eap_h_binary_case_bounded p table c : bounded (eap_h_binary_case p table c).
Proof. apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and;
  [apply eap_h_child_bounded | apply arithmetic_bounded_and;
    [apply eap_h_child_bounded | apply eap_pattern_bounded]]. Qed.
Lemma eap_h_term_step_bounded table c : bounded (eap_h_term_step_formula table c).
Proof. apply B_Imp; [apply B_Not, bounded_exists_bounded, eap_pattern_bounded |
  apply eap_h_unary_case_bounded]. Qed.
Lemma eap_h_formula_step_bounded terms formulas c : bounded (eap_h_formula_step_formula terms formulas c).
Proof. repeat first [apply eap_h_binary_case_bounded | apply eap_h_unary_case_bounded |
  apply B_Imp | apply B_Not]. Qed.
Lemma eap_h_diagram_bounded term_root c : bounded (eap_h_diagram_formula term_root c).
Proof.
  apply bounded_exists_bounded, bounded_exists_bounded, arithmetic_bounded_and;
    [apply eap_selected_bounded |]. apply arithmetic_bounded_and; apply bounded_forall_bounded, B_Imp.
  - apply eap_selected_bounded.
  - apply eap_h_term_step_bounded.
  - apply eap_selected_bounded.
  - apply eap_h_formula_step_bounded.
Qed.

Definition eap_u_relation p a c := eap_pattern_relation p (fun _ => a) (fun _ => 0) c.
Definition eap_b_relation p a b c :=
  eap_pattern_relation p (fun i => match i with O => a | _ => b end) (fun _ => 0) c.
Definition eap_h_unary_relation p table c :=
  exists a, a < c /\ bit_at table (N.to_nat a) = true /\ eap_u_relation p a c.
Definition eap_h_binary_relation p table c :=
  exists a b, a < c /\ b < c /\ bit_at table (N.to_nat a) = true /\
    bit_at table (N.to_nat b) = true /\ eap_b_relation p a b c.
Definition eap_h_term_step table c :=
  (exists n, n <= c /\ c = word_code (tree_bits (enc_term (Var (N.to_nat n))))) \/
  eap_h_unary_relation eap_vh_pattern table c.
Definition eap_h_formula_step terms formulas c :=
  eap_h_binary_relation eap_eq_pattern terms c \/
  eap_h_binary_relation eap_mem_pattern terms c \/
  eap_h_binary_relation eap_imp_pattern formulas c \/
  eap_h_unary_relation eap_not_pattern formulas c \/
  eap_h_unary_relation eap_all_pattern formulas c.

Lemma eap_unary_denote rho p a c :
  formula_denote rho (eap_unary_formula p a c) <->
  eap_u_relation p (term_denote rho a) (term_denote rho c).
Proof. apply eap_pattern_denote. Qed.
Lemma eap_binary_denote rho p a b c :
  formula_denote rho (eap_binary_formula p a b c) <->
  eap_b_relation p (term_denote rho a) (term_denote rho b) (term_denote rho c).
Proof.
  unfold eap_binary_formula. rewrite eap_pattern_denote.
  apply eap_pattern_relation_ext; intros [|i]; reflexivity.
Qed.

Lemma eap_h_child_denote rho table a c :
  formula_denote rho (eap_h_child_formula table a c) <->
  term_denote rho a < term_denote rho c /\
    bit_at (term_denote rho table) (N.to_nat (term_denote rho a)) = true.
Proof.
  unfold eap_h_child_formula. rewrite conjunction_denote by
    (apply bounded_formula_denote_dec; first [apply B_Not, B_Rel2 | apply eap_selected_bounded]).
  rewrite eap_selected_denote. cbn [formula_denote le Nat.eqb]. intuition lia.
Qed.

Lemma eap_h_unary_case_denote rho p table c :
  formula_denote rho (eap_h_unary_case p table c) <->
  eap_h_unary_relation p (term_denote rho table) (term_denote rho c).
Proof.
  unfold eap_h_unary_case.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, arithmetic_bounded_and;
    [apply eap_h_child_bounded | apply eap_pattern_bounded]).
  setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    first [apply eap_h_child_bounded | apply eap_pattern_bounded]).
  setoid_rewrite eap_h_child_denote. setoid_rewrite eap_unary_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_h_unary_relation. split.
  - intros [a [Ha [[Hlt Hbit] HR]]]. exists a. auto.
  - intros [a [Hlt [Hbit HR]]]. exists a. split; [lia |]. auto.
Qed.
Lemma eap_h_binary_case_denote rho p table c :
  formula_denote rho (eap_h_binary_case p table c) <->
  eap_h_binary_relation p (term_denote rho table) (term_denote rho c).
Proof.
  unfold eap_h_binary_case.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec,
    bounded_exists_bounded, arithmetic_bounded_and; [apply eap_h_child_bounded |
    apply arithmetic_bounded_and; [apply eap_h_child_bounded | apply eap_pattern_bounded]]).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec,
    arithmetic_bounded_and; [apply eap_h_child_bounded |
    apply arithmetic_bounded_and; [apply eap_h_child_bounded | apply eap_pattern_bounded]]].
  do 2 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    first [apply eap_h_child_bounded | apply eap_pattern_bounded | apply arithmetic_bounded_and;
      [apply eap_h_child_bounded | apply eap_pattern_bounded]]);
    setoid_rewrite eap_h_child_denote).
  setoid_rewrite eap_binary_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_h_binary_relation. split.
  - intros [a [Ha [b [Hb [[Halt Hba] [[Hblt Hbb] HR]]]]]]. exists a, b. auto.
  - intros [a [b [Halt [Hblt [Hba [Hbb HR]]]]]].
    exists a. split; [lia |]. exists b. split; [lia |]. auto.
Qed.
Lemma eap_h_var_denote rho n c :
  formula_denote rho (eap_h_var_formula n c) <->
  term_denote rho c = word_code (tree_bits (enc_term (Var (N.to_nat (term_denote rho n))))).
Proof. apply eap_h_var_correct. now rewrite N2Nat.id. Qed.

Lemma eap_h_term_step_denote rho table c :
  formula_denote rho (eap_h_term_step_formula table c) <->
  eap_h_term_step (term_denote rho table) (term_denote rho c).
Proof.
  unfold eap_h_term_step_formula. rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec, bounded_exists_bounded, eap_pattern_bounded).
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec, eap_pattern_bounded).
  setoid_rewrite eap_h_var_denote.
  rewrite eap_h_unary_case_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift. reflexivity.
Qed.
Lemma eap_h_formula_step_denote rho terms formulas c :
  formula_denote rho (eap_h_formula_step_formula terms formulas c) <->
  eap_h_formula_step (term_denote rho terms) (term_denote rho formulas) (term_denote rho c).
Proof.
  unfold eap_h_formula_step_formula. repeat rewrite eap_disjunction_denote by
    (apply bounded_formula_denote_dec; first [apply eap_h_binary_case_bounded | apply eap_h_unary_case_bounded]).
  rewrite !eap_h_binary_case_denote, !eap_h_unary_case_denote. reflexivity.
Qed.

Definition eap_h_diagram (term_root : bool) (c : N) :=
  exists terms formulas, terms <= 2 ^ N.succ c /\ formulas <= 2 ^ N.succ c /\
    bit_at (if term_root then terms else formulas) (N.to_nat c) = true /\
    (forall x, x <= c -> bit_at terms (N.to_nat x) = true -> eap_h_term_step terms x) /\
    (forall x, x <= c -> bit_at formulas (N.to_nat x) = true -> eap_h_formula_step terms formulas x).

Local Ltac eap_h_diagram_bound := repeat first
  [apply eap_selected_bounded | apply eap_h_term_step_bounded | apply eap_h_formula_step_bounded
  | apply arithmetic_bounded_and | apply bounded_forall_bounded | apply bounded_exists_bounded | apply B_Imp].

Lemma eap_h_diagram_denote rho term_root c :
  formula_denote rho (eap_h_diagram_formula term_root c) <-> eap_h_diagram term_root (term_denote rho c).
Proof.
  unfold eap_h_diagram_formula.
  rewrite bounded_exists_denote by (intros; apply bounded_formula_denote_dec; eap_h_diagram_bound).
  setoid_rewrite bounded_exists_denote at 1; [|intros; apply bounded_formula_denote_dec; eap_h_diagram_bound].
  do 2 (setoid_rewrite conjunction_denote at 1; try (apply bounded_formula_denote_dec;
    repeat first [apply eap_selected_bounded | apply eap_h_term_step_bounded | apply eap_h_formula_step_bounded |
      apply arithmetic_bounded_and | apply bounded_forall_bounded | apply B_Imp])).
  setoid_rewrite bounded_forall_denote.
  cbn [formula_denote term_denote exp2 succ arithmetic_fn1 extend_valuation].
  setoid_rewrite eap_selected_denote. setoid_rewrite eap_h_term_step_denote.
  setoid_rewrite eap_h_formula_step_denote.
  cbn [term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eap_h_diagram. destruct term_root; cbn [term_denote extend_valuation]; split.
  - intros (terms & Hterms & formulas & Hformulas & Hroot & Hterm & Hformula).
    exists terms, formulas. auto.
  - intros (terms & formulas & Hterms & Hformulas & Hroot & Hterm & Hformula).
    exists terms. split; [exact Hterms |]. exists formulas. auto.
  - intros (terms & Hterms & formulas & Hformulas & Hroot & Hterm & Hformula).
    exists terms, formulas. auto.
  - intros (terms & formulas & Hterms & Hformulas & Hroot & Hterm & Hformula).
    exists terms. split; [exact Hterms |]. exists formulas. auto.
Qed.

Example eap_h_term_template_delta0 : delta0b TEA (eap_h_term_graph (Var 0)) = true.
Proof. reflexivity. Qed.
Example eap_h_formula_template_delta0 : delta0b TEA (eap_h_formula_graph (Var 0)) = true.
Proof. reflexivity. Qed.
Example eap_h_term_template_scoped : scoped 1 (eap_h_term_graph (Var 0)) = true.
Proof. reflexivity. Qed.
Example eap_h_formula_template_scoped : scoped 1 (eap_h_formula_graph (Var 0)) = true.
Proof. reflexivity. Qed.

Print Assumptions eap_h_diagram_denote.
Print Assumptions eap_h_formula_template_delta0.
Print Assumptions eap_h_formula_template_scoped.
