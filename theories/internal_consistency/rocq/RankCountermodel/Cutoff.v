(** The arithmetic conjunct of the selector detects the first split point. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From AppendixA Require FiniteCodes.
From Uniform Require Language Selector.
From RankCountermodel Require Import Split.
From RankCountermodel Require Cofinal Levels.
Import FirstOrder.
Local Abbreviation tower := FiniteCodes.tower.

Lemma below_named N p (below : pi N p < N) : p = canonical (pi N p).
Proof. destruct p; [reflexivity | cbn [pi] in below; lia]. Qed.

Lemma order_below N v (below : pi N (v 0) < N) :
  holds N v (Selector.order (Language.V 0)).
Proof.
  split; [apply Nat.le_refl |]. split.
  - intros u outer w inner.
    exact (Nat.le_trans _ _ _ inner outer).
  - split.
    + intro u. change (pi N u <= pi N (v 0) \/ S (pi N (v 0)) <= pi N u). lia.
    + split.
      * intro u. exact (Nat.le_ge_cases (pi N u) (pi N (v 0))).
      * intros u l r. change (pi N u <= pi N (v 0)) in l.
        change (pi N (v 0) <= pi N u) in r. change (u = v 0).
        rewrite (below_named N u ltac:(lia)), (below_named N (v 0) below) at 1.
        f_equal; lia.
Qed.

Lemma arithmetic_below N v (below : pi N (v 0) < N) :
  holds N v (Selector.arithmetic (Language.V 0)).
Proof.
  intros u bound. change (pi N u <= pi N (v 0)) in bound.
  destruct u as [i|]; cbn [pi] in bound; [|lia]. split.
  - destruct i as [|i]; [left; reflexivity |].
    right. exists (canonical i). split; [change (i <= pi N (v 0)); lia | reflexivity].
  - intros w bound'. change (pi N w <= pi N (v 0)) in bound'.
    destruct w as [j|]; cbn [pi] in bound'; [|lia].
    change (Some (S i) <> Some 0 /\ (Some (S i) = Some (S j) -> Some i = Some j) /\
      Some (i+0) = Some i /\ Some (i+S j) = Some (S (i+j)) /\
      Some (i*0) = Some 0 /\ Some (i*S j) = Some (i*j+i)).
    repeat split; try congruence; f_equal; nia.
Qed.

Lemma ghost_plus_zero N : plus N ghost (canonical 0) <> ghost.
Proof. discriminate. Qed.

Lemma arithmetic_fails N v (hit : N <= pi N (v 0)) :
  ~ holds N v (Selector.arithmetic (Language.V 0)).
Proof.
  intro laws. destruct (laws ghost hit) as [_ all].
  destruct (all ghost hit) as [_ [_ [add_zero _]]].
  exact (ghost_plus_zero N add_zero).
Qed.

Theorem local_below k v :
  holds (Cofinal.code k) v Selector.local <-> pi (Cofinal.code k) (v 0) < Cofinal.code k.
Proof.
  set (N := Cofinal.code k). split.
  - intros [_ [arith _]]. destruct (Nat.lt_ge_cases (pi N (v 0)) N) as [ok|hit].
    + exact ok.
    + exfalso; exact (arithmetic_fails N v hit arith).
  - intro below. split; [exact (order_below N v below) |].
    split; [exact (arithmetic_below N v below) |].
    exists (canonical (tower (S (pi N (v 0))))).
    apply (Levels.realize N _ (pi N (v 0))).
    + unfold N. pose proof (Cofinal.past k); lia.
    + intro j. exact (proj1 (Cofinal.power_gap k j)).
    + exact below.
    + exact (below_named N (v 0) below).
    + reflexivity.
Qed.

Theorem good k {n} (rho : Fin n -> point) (g : term n) :
  sat (Cofinal.code k) rho (Selector.good g) <->
  pi (Cofinal.code k) (eval (Cofinal.code k) rho g) < Cofinal.code k.
Proof.
  set (N := Cofinal.code k). unfold Selector.good.
  rewrite (expansion N _ rho _ (fun j => eval N rho (Selector.valuation g j))
    (fun _ => eq_refl)).
  split.
  - intros [here _]. exact (proj1 (local_below k _) here).
  - intro small. split.
    + apply (proj2 (local_below k _)); exact small.
    + intros u bound. apply (proj2 (local_below k _)).
      change (pi N u <= pi N (eval N rho g)) in bound.
      change (pi N u < N). lia.
Qed.

Theorem boundary k {n} (rho : Fin n -> point) (g : term n) :
  sat (Cofinal.code k) rho (Selector.boundary g) <->
  eval (Cofinal.code k) rho g = canonical (Nat.pred (Cofinal.code k)).
Proof.
  change ((sat (Cofinal.code k) rho (Selector.good g) /\
          ~ sat (Cofinal.code k) rho (Selector.good (successor g))) <->
          eval (Cofinal.code k) rho g = canonical (Nat.pred (Cofinal.code k))).
  rewrite !good. set (N := Cofinal.code k).
  set (p := eval N rho g).
  change ((pi N p < N /\ ~ S (pi N p) < N) <-> p = canonical (Nat.pred N)).
  assert (pos : 0 < N) by (unfold N; pose proof (Cofinal.past k); lia).
  split.
  - intros [small last]. transitivity (canonical (pi N p)).
    + exact (below_named N p small).
    + f_equal; lia.
  - intros ->. cbn [pi canonical]; lia.
Qed.

Theorem finite k : sat (Cofinal.code k) origin Selector.finite_branch.
Proof.
  exists (canonical (Nat.pred (Cofinal.code k))).
  apply (proj2 (boundary k _ _)); reflexivity.
Qed.

Theorem level_at_boundary k {n} (rho : Fin n -> point) (g b : term n)
    (edge : sat (Cofinal.code k) rho (Selector.boundary g)) :
  sat (Cofinal.code k) rho (Selector.level g b) <->
  eval (Cofinal.code k) rho b = canonical (tower (Cofinal.code k)).
Proof.
  apply boundary in edge. set (N := Cofinal.code k) in *.
  assert (pos : 0 < N) by (unfold N; pose proof (Cofinal.past k); lia).
  assert (back : S (Nat.pred N) = N) by lia.
  split.
  - intro level. pose proof (Levels.level_project N rho g b level) as numeric.
    rewrite edge in numeric. cbn [pi canonical] in numeric. rewrite back in numeric.
    transitivity (canonical (pi N (eval N rho b))); [apply Levels.apart | now rewrite numeric].
    rewrite numeric. exact (not_eq_sym (proj1 (Cofinal.tower_gap k N))).
  - intro cap. apply (Levels.level_realize N rho g b (Nat.pred N)).
    + lia.
    + intro j. exact (proj1 (Cofinal.power_gap k j)).
    + lia.
    + exact edge.
    + now rewrite back.
Qed.

Corollary capacity k {n} (rho : Fin n -> point) (g b : term n)
    (edge : sat (Cofinal.code k) rho (Selector.boundary g)) :
  sat (Cofinal.code k) rho (Selector.level g b) ->
  eval (Cofinal.code k) rho b = canonical (tower (Cofinal.code k)).
Proof. exact (proj1 (level_at_boundary k rho g b edge)). Qed.

Print Assumptions arithmetic_fails.
Print Assumptions local_below.
Print Assumptions boundary.
Print Assumptions finite.
Print Assumptions level_at_boundary.
Print Assumptions capacity.
