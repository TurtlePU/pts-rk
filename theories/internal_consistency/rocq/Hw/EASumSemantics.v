(** Exact interpretation semantics for EA's functional presentation and the
    domain-explicit predicate arithmetic used by SUM. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories RelationalInterpretation EAInterpretation
  SuperexponentialCut EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers SumRelationalSemantics.
Unset Implicit Arguments.

Definition eas_domain M domain (x : er_carrier M) :=
  er_formula_denote M (fun _ => x) domain.

Theorem eas_one_slot M (A : er_algebra M) p rho tau :
  scoped 1 p = true -> er_equality M (rho 0) (tau 0) ->
  (er_formula_denote M rho p <-> er_formula_denote M tau p).
Proof.
  intros Hp He.
  assert (Hr : ren (fun _ => 0) p = p).
  { rewrite ren_as_subst. transitivity (subst Var p); [|apply subst_id].
    apply (subst_ext_scoped 1); [|exact Hp]. intros [|i] Hi; [reflexivity|lia]. }
  rewrite <- Hr.
  rewrite (er_formula_denote_ren M A rho (fun _ => 0) p),
    (er_formula_denote_ren M A tau (fun _ => 0) p).
  apply (er_formula_valuation_proper M A). intro i. exact He.
Qed.

Theorem eas_domain_denote M (A : er_algebra M) domain rho :
  scoped 1 domain = true ->
  (er_formula_denote M rho domain <-> eas_domain M domain (rho 0)).
Proof. intro H. apply (eas_one_slot M A); [exact H|apply er_eq_refl, A]. Qed.

Theorem eas_instantiate_domain M (A : er_algebra M) domain rho t x :
  scoped 1 domain = true -> er_term_denote M rho t x ->
  (er_formula_denote M rho (instantiate1 domain t) <-> eas_domain M domain x).
Proof.
  intros Hd Hx. unfold instantiate1.
  assert (Es : subst (slots1 t) domain = subst (fun _ => t) domain).
  { apply (subst_ext_scoped 1); [|exact Hd]. intros [|i] Hi; [reflexivity|lia]. }
  rewrite Es. apply (er_formula_denote_subst M A rho (fun _ => x) (fun _ => t)).
  intro i. exact Hx.
Qed.

Theorem eas_superexp_value M (A : er_algebra M) rho t x :
  er_term_denote M rho t x ->
  (er_formula_denote M rho (superexp_cut_formula t) <->
    eas_domain M superexp_cut_template x).
Proof.
  intro Hx. pose proof (eas_instantiate_domain M A superexp_cut_template rho t x
    (superexp_cut_formula_scoped 1 (Var 0) eq_refl) Hx) as H.
  unfold instantiate1, superexp_cut_template in H. rewrite superexp_cut_formula_subst in H.
  exact H.
Qed.

Theorem eas_double_superexp_value M (A : er_algebra M) rho t x :
  er_term_denote M rho t x ->
  (er_formula_denote M rho (double_superexp_cut_formula t) <->
    eas_domain M double_superexp_cut_template x).
Proof.
  intro Hx. pose proof (eas_instantiate_domain M A double_superexp_cut_template rho t x
    (double_superexp_cut_scoped 1 (Var 0) eq_refl) Hx) as H.
  unfold instantiate1, double_superexp_cut_template in H. rewrite double_superexp_cut_subst in H.
  exact H.
Qed.

Lemma eas_predicate_zero M (A : er_algebra M) rho i :
  er_formula_denote M rho (Eq (Var i) zero) <-> er_zero M (rho i).
Proof.
  split.
  - intro H. apply (proj1 (er_equal_term_evaluations M A rho (Var i) zero H (rho i))).
    apply er_eq_refl, A.
  - intro H. exact (er_eq_same_value M A rho (Var i) zero (rho i) (er_var_eval M A rho i) H).
Qed.

Lemma eas_predicate_unary M (A : er_algebra M) rho f i j :
  er_formula_denote M rho (Eq (Fn1 f (Var i)) (Var j)) <-> er_unary M f (rho i) (rho j).
Proof.
  transitivity (er_term_denote M rho (Fn1 f (Var i)) (rho j)).
  - split.
    + intro H. apply (proj2 (er_equal_term_evaluations M A rho _ _ H (rho j))).
      apply er_var_eval, A.
    + intro H. exact (er_eq_same_value M A rho _ _ (rho j) H (er_var_eval M A rho j)).
  - apply erv_unary_variable, A.
Qed.

Lemma eas_predicate_binary M (A : er_algebra M) rho f i j k :
  er_formula_denote M rho (Eq (Fn2 f (Var i) (Var j)) (Var k)) <->
  er_binary M f (rho i) (rho j) (rho k).
Proof.
  transitivity (er_term_denote M rho (Fn2 f (Var i) (Var j)) (rho k)).
  - split.
    + intro H. apply (proj2 (er_equal_term_evaluations M A rho _ _ H (rho k))).
      apply er_var_eval, A.
    + intro H. exact (er_eq_same_value M A rho _ _ (rho k) H (er_var_eval M A rho k)).
  - apply erv_binary_variables, A.
Qed.

Theorem eas_interpretation_denote M (A : er_algebra M) domain p :
  scoped 1 domain = true -> formula_wf TPred p = true -> forall rho,
  (er_formula_denote M rho (translate (ea_arithmetic_interpretation domain) p) <->
    sum_rel_denote M (eas_domain M domain) rho p).
Proof.
  intro Hd. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp]; intros Hw rho.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ha Hb].
    destruct (predicate_term_is_variable a Ha) as [i ->].
    destruct (predicate_term_is_variable b Hb) as [j ->].
    change (er_formula_denote M rho (Eq (Var i) (Var j)) <-> er_equality M (rho i) (rho j)).
    exact (er_eq_values M A rho _ _ _ _ (er_var_eval M A rho i) (er_var_eval M A rho j)).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ha].
    destruct (predicate_term_is_variable a Ha) as [i ->]. apply eas_predicate_zero, A.
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[_ Ha] Hb].
    destruct (predicate_term_is_variable a Ha) as [i ->].
    destruct (predicate_term_is_variable b Hb) as [j ->].
    destruct r as [|[|r]].
    + change (er_formula_denote M rho (le (Var i) (Var j)) <-> er_order M (rho i) (rho j)).
      exact (er_le_values M A rho _ _ _ _ (er_var_eval M A rho i) (er_var_eval M A rho j)).
    + apply (eas_predicate_unary M A rho 0).
    + apply (eas_predicate_unary M A rho 1).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ Ha] Hb] Hc].
    destruct (predicate_term_is_variable a Ha) as [i ->].
    destruct (predicate_term_is_variable b Hb) as [j ->].
    destruct (predicate_term_is_variable c Hc) as [k ->].
    destruct r; [apply (eas_predicate_binary M A rho 0)|apply (eas_predicate_binary M A rho 1)].
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [translate er_formula_denote sum_rel_denote]. now rewrite (IHp Hp rho), (IHq Hq rho).
  - cbn [formula_wf] in Hw. cbn [translate er_formula_denote sum_rel_denote]. now rewrite (IHp Hw rho).
  - cbn [formula_wf] in Hw. change ((forall x,
      er_formula_denote M (er_extend M x rho) domain ->
      er_formula_denote M (er_extend M x rho) (translate (ea_arithmetic_interpretation domain) p)) <->
      forall x, eas_domain M domain x -> sum_rel_denote M (eas_domain M domain) (er_extend M x rho) p).
    split; intros H x Hx.
    + apply (proj1 (IHp Hw (er_extend M x rho))), H.
      apply (proj2 (eas_domain_denote M A domain (er_extend M x rho) Hd)), Hx.
    + apply (proj2 (IHp Hw (er_extend M x rho))), H.
      apply (proj1 (eas_domain_denote M A domain (er_extend M x rho) Hd)), Hx.
Qed.

Print Assumptions eas_one_slot.
Print Assumptions eas_instantiate_domain.
Print Assumptions eas_superexp_value.
Print Assumptions eas_double_superexp_value.
Print Assumptions eas_interpretation_denote.
