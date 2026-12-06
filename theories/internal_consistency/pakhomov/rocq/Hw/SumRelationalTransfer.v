(** Formula composition for a two-component domain. The source domain only
    has to contain sums of two elements of the component domain. Bounded
    subpair coverage supplies every needed source-domain witness. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Theories RelationalInterpretation EARelationalSemantics
  SumInterpretation SumArithmeticLaws SumAtomicArithmetic SumRelationalSemantics SumRelationalPairs.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition sum_rel_atomic_contract M DS D : Prop := forall p rho tau,
  (match p with Imp _ _ | Not _ | All _ => false | _ => true end) = true ->
  formula_wf TPred p = true -> sum_rel_pair_valuation M D rho tau ->
  (sum_rel_denote M DS rho p <-> sum_rel_denote M D tau (sum_matrix p)).

Definition sum_rel_contains_pairs M (DS D : er_carrier M -> Prop) : Prop := forall u v x,
  D u -> D v -> er_addition M u v x -> DS x.

Theorem sum_rel_bounded_transfer M (B : sum_basic_laws M) (A : sum_add_laws M)
    DS D (HD : sum_downward M D) (cover : sum_rel_contains_pairs M DS D)
    (atoms : sum_rel_atomic_contract M DS D) p :
  bounded p -> formula_wf TPred p = true -> forall rho tau,
  sum_rel_pair_valuation M D rho tau ->
  (sum_rel_denote M DS rho p <-> sum_rel_denote M D tau (sum_matrix p)).
Proof.
  intro Hb. induction Hb; intros Hw rho tau Hpair.
  1-4: apply atoms; [reflexivity|exact Hw|exact Hpair].
  - cbn [formula_wf] in Hw. cbn [sum_matrix sum_rel_denote].
    now rewrite (IHHb Hw rho tau Hpair).
  - cbn [formula_wf] in Hw. apply andb_true_iff in Hw as [Hp Hq].
    cbn [sum_matrix sum_rel_denote]. now rewrite (IHHb1 Hp rho tau Hpair), (IHHb2 Hq rho tau Hpair).
  - cbn [formula_wf] in Hw. repeat rewrite andb_true_iff in Hw.
    destruct Hw as [[[_ _] Ht] Hp].
    destruct (predicate_term_is_variable t Ht) as [j ->].
    destruct j as [|j]; [discriminate|].
    change ((forall x, DS x ->
      sum_rel_denote M DS (er_extend M x rho) (Rel2 0 (Var 0) (Var (S j))) ->
      sum_rel_denote M DS (er_extend M x rho) p) <->
      forall v, D v ->
        sum_rel_denote M D (er_extend M v tau) (Rel2 0 (Var 0) (Var (2*S j))) ->
        forall u, D u ->
          sum_rel_denote M D (er_extend M u (er_extend M v tau))
            (Rel2 0 (Var 0) (Var (2*S j))) ->
          sum_rel_denote M D (er_extend M u (er_extend M v tau)) (sum_matrix p)).
    replace (2*S j) with (S (S (2*j))) by lia.
    cbn [sum_rel_denote sum_rel_term er_extend].
    destruct (Hpair j) as [HDa [HDb Hsum]]. split.
    + intros Hall v Hv Hvb u Hu Hua.
      destruct (sum_subpair_exists M B A (tau (2*j)) (tau (S (2*j))) (rho j) u v Hsum Hua Hvb)
        as [w [Hwc Huv]].
      apply (proj1 (IHHb Hp (er_extend M w rho) (er_extend M u (er_extend M v tau))
        (sum_rel_pair_extend M D rho tau w u v Hpair Hu Hv Huv))).
      exact (Hall w (cover u v w Hu Hv Huv) Hwc).
    + intros Hall w Hw Hwc.
      destruct (sum_subpair_coverage M B A (tau (2*j)) (tau (S (2*j))) (rho j) w Hsum Hwc)
        as [u [v [Hua [Hvb Huv]]]].
      assert (Hu : D u) by (exact (HD u (tau (2*j)) HDa Hua)).
      assert (Hv : D v) by (exact (HD v (tau (S (2*j))) HDb Hvb)).
      apply (proj2 (IHHb Hp (er_extend M w rho) (er_extend M u (er_extend M v tau))
        (sum_rel_pair_extend M D rho tau w u v Hpair Hu Hv Huv))).
      exact (Hall v Hv Hvb u Hu Hua).
Qed.

Theorem sum_rel_pi1_forward M (B : sum_basic_laws M) (A : sum_add_laws M)
    DS D (HD : sum_downward M D) (cover : sum_rel_contains_pairs M DS D)
    (atoms : sum_rel_atomic_contract M DS D)
    (sums : forall u v, D u -> D v -> exists x, er_addition M u v x) p :
  pi1_matrixb p = true -> formula_wf TPred p = true -> forall rho tau,
  sum_rel_pair_valuation M D rho tau ->
  sum_rel_denote M DS rho p -> sum_rel_denote M D tau (sum_translation p).
Proof.
  revert p. fix IH 1. intros p Hp Hw rho tau Hpair Hsource.
  rewrite sum_translation_unfold. destruct (boundedb p) eqn:Hb.
  - exact (proj1 (sum_rel_bounded_transfer M B A DS D HD cover atoms p
      (boundedb_sound p Hb) Hw rho tau Hpair) Hsource).
  - assert (Hnext : match p with All q => pi1_matrixb q | _ => false end = true).
    { rewrite sum_pi1_matrixb_unfold, Hb in Hp. exact Hp. }
    destruct p as [a b|r a|r a b|r a b c|p q|p|p]; try discriminate.
    change (forall v, D v -> forall u, D u ->
      sum_rel_denote M D (er_extend M u (er_extend M v tau)) (sum_translation p)).
    intros v Hv u Hu. destruct (sums u v Hu Hv) as [x Hsum].
    apply (IH p Hnext Hw (er_extend M x rho) (er_extend M u (er_extend M v tau))
      (sum_rel_pair_extend M D rho tau x u v Hpair Hu Hv Hsum)).
    exact (Hsource x (cover u v x Hu Hv Hsum)).
Qed.

Print Assumptions sum_rel_bounded_transfer.
Print Assumptions sum_rel_pi1_forward.
