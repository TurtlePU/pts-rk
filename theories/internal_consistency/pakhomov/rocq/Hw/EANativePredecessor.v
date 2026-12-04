(** Bounded predecessor existence, derived from the original EA induction
    scheme rather than assumed as a property of the carrier. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EARelationalValueHelpers
  EANativeInduction EANativeOrder.
Unset Implicit Arguments.

Lemma ean_zero_variable M (A : er_algebra M) rho i :
  er_formula_denote M rho (Eq (Var i) zero) <-> er_zero M (rho i).
Proof.
  split.
  - intro H. apply (proj1 (er_equal_term_evaluations M A rho (Var i) zero H (rho i))).
    apply er_var_eval, A.
  - intro H. exact (er_eq_same_value M A rho (Var i) zero (rho i)
      (er_var_eval M A rho i) H).
Qed.

Lemma ean_successor_variables M (A : er_algebra M) rho i j :
  er_formula_denote M rho (Eq (succ (Var i)) (Var j)) <->
    er_successor M (rho i) (rho j).
Proof.
  transitivity (er_term_denote M rho (succ (Var i)) (rho j)).
  - split.
    + intro H. apply (proj2 (er_equal_term_evaluations M A rho _ _ H (rho j))).
      apply er_var_eval, A.
    + intro H. exact (er_eq_same_value M A rho _ _ (rho j) H (er_var_eval M A rho j)).
  - apply (erv_unary_variable M A rho 0 i).
Qed.

Theorem ean_predecessor_cases M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) b : er_zero M b \/
    exists a, er_order M a b /\ er_successor M a b.
Proof.
  pose (A := er_model_algebra M HM).
  apply (ean_definable_induction M classic HM (fun x => er_zero M x \/
    exists a, er_order M a x /\ er_successor M a x)).
  - exists (Or (Eq (Var 0) zero)
      (ean_exists_bounded (Var 1) (Eq (succ (Var 0)) (Var 1)))), (fun _ => b).
    split; [reflexivity|]. intro x.
    rewrite (er_or_denote M classic), (ean_zero_variable M A),
      (ean_exists_bounded_denote M classic A).
    setoid_rewrite (ean_le_variables M A).
    setoid_rewrite (ean_successor_variables M A). reflexivity.
  - intros z Hz. now left.
  - intros x sx Hsx _. right. exists x. split; [|exact Hsx].
    exact (ean_successor_le M classic HM x sx Hsx).
Qed.

Theorem ean_predecessor M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) b : ~ er_zero M b -> exists a, er_successor M a b.
Proof.
  intro Hnz. destruct (ean_predecessor_cases M classic HM b) as [Hz|[a [_ Ha]]].
  - contradiction.
  - now exists a.
Qed.

Theorem ean_successor_below M (classic : forall P : Prop, ~~P -> P)
    (HM : er_model M) a b : er_order M a b -> ~ er_equality M a b ->
    exists s, er_successor M a s /\ er_order M s b.
Proof.
  intros Hab Hne. destruct (er_unary_total M (er_model_algebra M HM) 0 a) as [s Hs].
  exists s. split; [exact Hs|].
  destruct (ean_order_discrete M classic HM a b s Hs Hab); [contradiction|assumption].
Qed.

Print Assumptions ean_predecessor_cases.
Print Assumptions ean_predecessor.
Print Assumptions ean_successor_below.
