(** Bounded numerical Ax/MP/Gen clauses over a chronological claim array.
    The axiom graph is an explicit interface until the exact frozen guarded
    axiom predicate is connected.  No alternative calculus is declared. *)
From Stdlib Require Import NArith.NArith Bool.Bool.
From Hw Require Import Syntax Theories Hilbert BinaryCodec SyntaxCodec BitAccess
  ArithmeticGraphs ArithmeticSemantics TraceFormulas EAProofSyntaxV1
  EAProofPredicateHilbertSyntax EAProofPredicateHilbertPatterns
  EAProofPredicateHilbertBindings.
Unset Implicit Arguments.
Open Scope N_scope.

Definition eph_mp_matrix A w n claim reason i j ai aj :=
  And (le (succ i) n) (And (le (succ j) n)
    (And (field_formula A w i ai) (And (field_formula A w j aj)
      (And (eph_mp_formula i j reason) (eph_imp_formula aj claim ai))))).
Definition eph_gen_matrix A w n claim reason i ai :=
  And (le (succ i) n) (And (field_formula A w i ai)
    (And (eph_gen_formula i reason) (eph_all_formula ai claim))).
Definition eph_mp_clause cap A w n claim reason := eph_exists 4 cap
  (eph_mp_matrix (eph_lift 4 A) (eph_lift 4 w) (eph_lift 4 n)
    (eph_lift 4 claim) (eph_lift 4 reason) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition eph_gen_clause cap A w n claim reason := eph_exists 2 cap
  (eph_gen_matrix (eph_lift 2 A) (eph_lift 2 w) (eph_lift 2 n)
    (eph_lift 2 claim) (eph_lift 2 reason) (Var 1) (Var 0)).
Definition eph_ax_clause (ax : term -> term -> formula) cap claim reason :=
  bounded_exists cap
    (And (ax (Var 0) (ren_term S claim)) (eph_ax_formula (Var 0) (ren_term S reason))).
Definition eph_rule_formula ax cap A w n claim reason :=
  Or (eph_ax_clause ax cap claim reason)
    (Or (eph_mp_clause cap A w n claim reason) (eph_gen_clause cap A w n claim reason)).

Local Ltac eph_rule_bound := repeat first
  [apply arithmetic_bounded_and | apply field_formula_bounded
  | apply eph_mp_bounded | apply eph_imp_bounded | apply eph_gen_bounded
  | apply eph_all_bounded | apply eph_ax_bounded | apply B_Rel2
  | apply B_Eq | apply B_Not | apply B_Imp | assumption].

Lemma eph_mp_matrix_bounded A w n c r i j ai aj : bounded (eph_mp_matrix A w n c r i j ai aj).
Proof. unfold eph_mp_matrix. eph_rule_bound. Qed.
Lemma eph_gen_matrix_bounded A w n c r i ai : bounded (eph_gen_matrix A w n c r i ai).
Proof. unfold eph_gen_matrix. eph_rule_bound. Qed.
Lemma eph_mp_clause_bounded cap A w n c r : bounded (eph_mp_clause cap A w n c r).
Proof. apply eph_exists_bounded, eph_mp_matrix_bounded. Qed.
Lemma eph_gen_clause_bounded cap A w n c r : bounded (eph_gen_clause cap A w n c r).
Proof. apply eph_exists_bounded, eph_gen_matrix_bounded. Qed.
Lemma eph_ax_clause_bounded ax cap c r : (forall a b, bounded (ax a b)) ->
  bounded (eph_ax_clause ax cap c r).
Proof. intro H. apply bounded_exists_bounded, arithmetic_bounded_and;
  [apply H|apply eph_ax_bounded]. Qed.
Lemma eph_rule_bounded ax cap A w n c r : (forall a b, bounded (ax a b)) ->
  bounded (eph_rule_formula ax cap A w n c r).
Proof. intro H. unfold eph_rule_formula, Or. apply B_Imp;
  [apply B_Not, eph_ax_clause_bounded, H|]. apply B_Imp;
  [apply B_Not, eph_mp_clause_bounded|apply eph_gen_clause_bounded]. Qed.

Lemma eph_mp_matrix_language A w n c r i j ai aj :
  term_wf TEA A = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA c = true -> term_wf TEA r = true -> term_wf TEA i = true ->
  term_wf TEA j = true -> term_wf TEA ai = true -> term_wf TEA aj = true ->
  formula_wf TEA (eph_mp_matrix A w n c r i j ai aj) = true.
Proof.
  intros HA Hw Hn Hc Hr Hi Hj Hai Haj. unfold eph_mp_matrix, And, le, succ.
  cbn [formula_wf term_wf fn1_ok fn2_ok rel2_ok].
  rewrite !field_formula_language, eph_mp_language, eph_imp_language by assumption.
  now rewrite ?HA, ?Hw, ?Hn, ?Hc, ?Hr, ?Hi, ?Hj, ?Hai, ?Haj.
Qed.
Lemma eph_gen_matrix_language A w n c r i ai :
  term_wf TEA A = true -> term_wf TEA w = true -> term_wf TEA n = true ->
  term_wf TEA c = true -> term_wf TEA r = true -> term_wf TEA i = true ->
  term_wf TEA ai = true -> formula_wf TEA (eph_gen_matrix A w n c r i ai) = true.
Proof.
  intros HA Hw Hn Hc Hr Hi Hai. unfold eph_gen_matrix, And, le, succ.
  cbn [formula_wf term_wf fn1_ok fn2_ok rel2_ok].
  rewrite field_formula_language, eph_gen_language, eph_all_language by assumption.
  now rewrite ?HA, ?Hw, ?Hn, ?Hc, ?Hr, ?Hi, ?Hai.
Qed.
Lemma eph_mp_clause_language cap A w n c r :
  term_wf TEA cap = true -> term_wf TEA A = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA c = true -> term_wf TEA r = true ->
  formula_wf TEA (eph_mp_clause cap A w n c r) = true.
Proof. intros. apply eph_exists_language; [assumption|]. apply eph_mp_matrix_language;
  rewrite ?eph_lift_language; assumption || reflexivity. Qed.
Lemma eph_gen_clause_language cap A w n c r :
  term_wf TEA cap = true -> term_wf TEA A = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA c = true -> term_wf TEA r = true ->
  formula_wf TEA (eph_gen_clause cap A w n c r) = true.
Proof. intros. apply eph_exists_language; [assumption|]. apply eph_gen_matrix_language;
  rewrite ?eph_lift_language; assumption || reflexivity. Qed.
Lemma eph_ax_clause_language ax cap c r :
  (forall a b, term_wf TEA a = true -> term_wf TEA b = true -> formula_wf TEA (ax a b) = true) ->
  term_wf TEA cap = true -> term_wf TEA c = true -> term_wf TEA r = true ->
  formula_wf TEA (eph_ax_clause ax cap c r) = true.
Proof.
  intros Hax Hcap Hc Hr. apply bounded_exists_language; [exact Hcap|].
  cbn [And formula_wf]. rewrite Hax, eph_ax_language; rewrite ?term_wf_ren; assumption || reflexivity.
Qed.
Lemma eph_rule_language ax cap A w n c r :
  (forall a b, term_wf TEA a = true -> term_wf TEA b = true -> formula_wf TEA (ax a b) = true) ->
  term_wf TEA cap = true -> term_wf TEA A = true -> term_wf TEA w = true ->
  term_wf TEA n = true -> term_wf TEA c = true -> term_wf TEA r = true ->
  formula_wf TEA (eph_rule_formula ax cap A w n c r) = true.
Proof. intros. unfold eph_rule_formula, Or; cbn [formula_wf].
  rewrite eph_ax_clause_language, eph_mp_clause_language, eph_gen_clause_language by assumption. reflexivity. Qed.

Definition eph_mp_values cap A width n claim reason := exists i j ai aj,
  i <= cap /\ j <= cap /\ ai <= cap /\ aj <= cap /\
  N.succ i <= n /\ N.succ j <= n /\
  ai = field_at width A (N.to_nat i) /\ aj = field_at width A (N.to_nat j) /\
  reason = eph_code (enc_justification (MP (N.to_nat i) (N.to_nat j))) /\
  eph_imp_relation aj claim ai.
Definition eph_gen_values cap A width n claim reason := exists i ai,
  i <= cap /\ ai <= cap /\ N.succ i <= n /\ ai = field_at width A (N.to_nat i) /\
  reason = eph_code (enc_justification (Gen (N.to_nat i))) /\ eph_all_relation ai claim.

Lemma eph_mp_matrix_denote rho A w n claim reason i j ai aj :
  formula_denote rho (eph_mp_matrix A w n claim reason i j ai aj) <->
  N.succ (term_denote rho i) <= term_denote rho n /\
  N.succ (term_denote rho j) <= term_denote rho n /\
  term_denote rho ai = field_at (N.to_nat (term_denote rho w)) (term_denote rho A)
    (N.to_nat (term_denote rho i)) /\
  term_denote rho aj = field_at (N.to_nat (term_denote rho w)) (term_denote rho A)
    (N.to_nat (term_denote rho j)) /\
  term_denote rho reason = eph_code (enc_justification
    (MP (N.to_nat (term_denote rho i)) (N.to_nat (term_denote rho j)))) /\
  eph_imp_relation (term_denote rho aj) (term_denote rho claim) (term_denote rho ai).
Proof.
  unfold eph_mp_matrix. do 5 (rewrite conjunction_denote by (apply bounded_formula_denote_dec; eph_rule_bound)).
  rewrite !field_formula_access, eph_mp_numeric, eph_imp_numeric. reflexivity.
Qed.
Lemma eph_gen_matrix_denote rho A w n claim reason i ai :
  formula_denote rho (eph_gen_matrix A w n claim reason i ai) <->
  N.succ (term_denote rho i) <= term_denote rho n /\
  term_denote rho ai = field_at (N.to_nat (term_denote rho w)) (term_denote rho A)
    (N.to_nat (term_denote rho i)) /\
  term_denote rho reason = eph_code (enc_justification (Gen (N.to_nat (term_denote rho i)))) /\
  eph_all_relation (term_denote rho ai) (term_denote rho claim).
Proof.
  unfold eph_gen_matrix. do 3 (rewrite conjunction_denote by (apply bounded_formula_denote_dec; eph_rule_bound)).
  rewrite field_formula_access, eph_gen_numeric, eph_all_numeric. reflexivity.
Qed.

Theorem eph_mp_clause_denote rho cap A w n claim reason :
  formula_denote rho (eph_mp_clause cap A w n claim reason) <->
  eph_mp_values (term_denote rho cap) (term_denote rho A) (N.to_nat (term_denote rho w))
    (term_denote rho n) (term_denote rho claim) (term_denote rho reason).
Proof.
  unfold eph_mp_clause. rewrite eph_exists_denote by apply eph_mp_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eph_mp_matrix_denote.
  cbn [eph_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eph_mp_values. split.
  - intros [i [Hi [j [Hj [ai [Hai [aj [Haj H]]]]]]]]. exists i,j,ai,aj. tauto.
  - intros [i [j [ai [aj [Hi [Hj [Hai [Haj H]]]]]]]].
    exists i. split; [exact Hi|]. exists j. split; [exact Hj|].
    exists ai. split; [exact Hai|]. exists aj. auto.
Qed.
Theorem eph_gen_clause_denote rho cap A w n claim reason :
  formula_denote rho (eph_gen_clause cap A w n claim reason) <->
  eph_gen_values (term_denote rho cap) (term_denote rho A) (N.to_nat (term_denote rho w))
    (term_denote rho n) (term_denote rho claim) (term_denote rho reason).
Proof.
  unfold eph_gen_clause. rewrite eph_exists_denote by apply eph_gen_matrix_bounded.
  cbn [eph_witnesses]. setoid_rewrite eph_gen_matrix_denote.
  cbn [eph_lift term_denote extend_valuation]. repeat setoid_rewrite term_denote_lift.
  unfold eph_gen_values. split.
  - intros [i [Hi [ai [Hai H]]]]. exists i,ai. tauto.
  - intros [i [ai [Hi [Hai H]]]]. exists i. split; [exact Hi|]. exists ai. auto.
Qed.

Print Assumptions eph_rule_bounded.
Print Assumptions eph_rule_language.
Print Assumptions eph_mp_clause_denote.
Print Assumptions eph_gen_clause_denote.
