(** Valuations represented by pairs in the bounded SUM domain. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import EARelationalSemantics.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition sum_rel_pair_valuation M (D : er_carrier M -> Prop) rho tau :=
  forall i, D (tau (2*i)) /\ D (tau (S (2*i))) /\
    er_addition M (tau (2*i)) (tau (S (2*i))) (rho i).

Theorem sum_rel_pair_extend M D rho tau x u v :
  sum_rel_pair_valuation M D rho tau -> D u -> D v -> er_addition M u v x ->
  sum_rel_pair_valuation M D (er_extend M x rho) (er_extend M u (er_extend M v tau)).
Proof.
  intros Hpair Hu Hv Hsum [|i].
  - cbn [er_extend]. auto.
  - replace (2*S i) with (S (S (2*i))) by lia.
    cbn [er_extend]. exact (Hpair i).
Qed.

Theorem sum_rel_pair_domain M D rho tau :
  sum_rel_pair_valuation M D rho tau -> forall i, D (tau i).
Proof.
  intros Hpair i. pose (j := i / 2).
  assert (E : i = 2*j \/ i = S (2*j)).
  { pose proof (Nat.div_mod i 2 ltac:(lia)) as Hdiv.
    pose proof (Nat.mod_upper_bound i 2 ltac:(lia)) as Hmod. unfold j. lia. }
  destruct E as [E|E]; rewrite E;
    [exact (proj1 (Hpair j))|exact (proj1 (proj2 (Hpair j)))].
Qed.

Print Assumptions sum_rel_pair_extend.
Print Assumptions sum_rel_pair_domain.
