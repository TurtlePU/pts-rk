(** Atomic transfer for the literal bounded SUM formulas. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics RelationalInterpretation HInterpretation
  SumInterpretation SumArithmeticLaws SumAtomicArithmetic SumFiniteArithmetic
  SumRelationalSemantics SumRelationalPairs SumRelationalTransfer
  SumMultiplicationArithmetic SumMultiplicationFormulaSemantics.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Local Opaque sum_rel_denote.

Definition sum_rel_multiplication_agreement M D :=
  forall rho i j k x y z,
  D (rho (2*i)) -> D (rho (S (2*i))) ->
  D (rho (2*j)) -> D (rho (S (2*j))) ->
  D (rho (2*k)) -> D (rho (S (2*k))) ->
  er_addition M (rho (2*i)) (rho (S (2*i))) x ->
  er_addition M (rho (2*j)) (rho (S (2*j))) y ->
  er_addition M (rho (2*k)) (rho (S (2*k))) z ->
  (er_multiplication M x y z <-> sum_rel_denote M D rho
    (sum_multiplication_formula (Var (2*i)) (Var (S (2*i)))
      (Var (2*j)) (Var (S (2*j))) (Var (2*k)) (Var (S (2*k))))).

Theorem sum_rel_atomic_agreement_with_multiplication M (B : sum_basic_laws M)
    (A : sum_add_laws M) (E : sum_exp_laws M) (classic : sum_classical)
    DS D (HD : sum_downward M D) (HMul : sum_rel_multiplication_agreement M D)
    p :
  (match p with Imp _ _ | Not _ | All _ => false | _ => true end) = true ->
  formula_wf TPred p = true -> forall rho tau,
  sum_rel_pair_valuation M D rho tau ->
  (sum_rel_denote M DS rho p <-> sum_rel_denote M D tau (sum_matrix p)).
Proof.
  destruct p as [t u|r t|r t u|r t u v|p q|p|p];
    intros Hatom Hw rho tau Hpair; try discriminate.
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Ht Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    change (er_equality M (rho i) (rho j) <-> sum_rel_denote M D tau
      (sum_equality_formula (Var (2*i)) (Var (S (2*i))) (Var (2*j)) (Var (S (2*j))))).
    rewrite (sum_rel_equality_formula_denote M classic).
    exact (sum_equality_adequate M B A D HD _ _ _ _ _ _
      (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
      (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j)))).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [_ Ht].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    change (er_zero M (rho i) <-> sum_rel_denote M D tau
      (And (sum_zero_atom (Var (2*i))) (sum_zero_atom (Var (S (2*i)))))).
    rewrite (sum_rel_and M classic).
    exact (sum_zero_adequate M B A _ _ _ (proj2 (proj2 (Hpair i)))).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[_ Ht] Hu].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct r as [|[|r]].
    + change (er_order M (rho i) (rho j) <-> sum_rel_denote M D tau
        (sum_order_formula (Var (2*i)) (Var (S (2*i))) (Var (2*j)) (Var (S (2*j))))).
      rewrite (sum_rel_order_formula_denote M classic).
      exact (sum_order_adequate M B A D HD _ _ _ _ _ _
        (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
        (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j)))).
    + change (er_successor M (rho i) (rho j) <-> sum_rel_denote M D tau
        (sum_successor_formula (Var (2*i)) (Var (S (2*i))) (Var (2*j)) (Var (S (2*j))))).
      rewrite (sum_rel_successor_formula_denote M classic).
      exact (sum_successor_adequate M B A classic D HD _ _ _ _ _ _
        (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
        (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j)))).
    + change (er_exponent M (rho i) (rho j) <-> sum_rel_denote M D tau
        (sum_exponent_formula (Var (2*i)) (Var (S (2*i))) (Var (2*j)) (Var (S (2*j))))).
      rewrite (sum_rel_exponent_formula_denote M classic).
      exact (sum_exponent_adequate M B A E classic D HD _ _ _ _ _ _
        (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
        (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j)))).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ Ht] Hu] Hv].
    destruct (predicate_term_is_variable t Ht) as [i ->].
    destruct (predicate_term_is_variable u Hu) as [j ->].
    destruct (predicate_term_is_variable v Hv) as [k ->].
    destruct r.
    + change (er_addition M (rho i) (rho j) (rho k) <-> sum_rel_denote M D tau
        (sum_addition_formula (Var (2*i)) (Var (S (2*i)))
          (Var (2*j)) (Var (S (2*j))) (Var (2*k)) (Var (S (2*k))))).
      rewrite (sum_rel_addition_formula_denote M classic B).
      exact (sum_addition_adequate M B A D HD _ _ _ _ _ _ _ _ _
        (proj1 (Hpair i)) (proj1 (proj2 (Hpair i)))
        (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
        (proj1 (Hpair k)) (proj1 (proj2 (Hpair k)))
        (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j))) (proj2 (proj2 (Hpair k)))).
    + change (er_multiplication M (rho i) (rho j) (rho k) <-> sum_rel_denote M D tau
        (sum_multiplication_formula (Var (2*i)) (Var (S (2*i)))
          (Var (2*j)) (Var (S (2*j))) (Var (2*k)) (Var (S (2*k))))).
      exact (HMul tau i j k (rho i) (rho j) (rho k)
        (proj1 (Hpair i)) (proj1 (proj2 (Hpair i)))
        (proj1 (Hpair j)) (proj1 (proj2 (Hpair j)))
        (proj1 (Hpair k)) (proj1 (proj2 (Hpair k)))
        (proj2 (proj2 (Hpair i))) (proj2 (proj2 (Hpair j))) (proj2 (proj2 (Hpair k)))).
Qed.

Print Assumptions sum_rel_atomic_agreement_with_multiplication.

Theorem sum_rel_multiplication_agreement_from_laws M (B : sum_basic_laws M)
    (A : sum_add_laws M) (Mul : sum_mul_laws M) (Half : sum_halving_law M)
    (classic : sum_classical) D (HD : sum_downward M D) :
  sum_rel_multiplication_agreement M D.
Proof.
  intros rho i j k x y z Ha Hb Hc Hd He Hf Hab Hcd Hef.
  rewrite (sum_rel_multiplication_formula_denote M classic B).
  exact (sum_multiplication_adequate M B A Mul Half classic D HD _ _ _ _ _ _ x y z
    Ha Hb Hc Hd He Hf Hab Hcd Hef).
Qed.

Theorem sum_rel_atomic_agreement M (B : sum_basic_laws M)
    (A : sum_add_laws M) (Mul : sum_mul_laws M) (E : sum_exp_laws M)
    (Half : sum_halving_law M) (classic : sum_classical)
    DS D (HD : sum_downward M D) : sum_rel_atomic_contract M DS D.
Proof.
  intros p rho tau Hatom Hw Hpair.
  exact (sum_rel_atomic_agreement_with_multiplication M B A E classic DS D HD
    (sum_rel_multiplication_agreement_from_laws M B A Mul Half classic D HD)
    p Hatom Hw rho tau Hpair).
Qed.

Print Assumptions sum_rel_multiplication_agreement_from_laws.
Print Assumptions sum_rel_atomic_agreement.
