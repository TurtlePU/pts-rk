(** Finite-array witness form of the literal bounded SUM multiplication
    template. Only the first sixteen values of each array are inspected. *)
From Stdlib Require Import Arith.PeanoNat.
From Hw Require Import EARelationalSemantics SumFiniteArithmetic.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Definition sum_product_piece M D a b u v e f :=
  (exists p, D p /\ er_order M p e /\ er_multiplication M a b p /\ er_addition M u v p) \/
  (exists p, D p /\ er_order M p f /\ er_multiplication M a b p /\ er_addition M u v p).

Definition sum_pair_multiplication M D a b c d e f :=
  exists a1 a2 b1 b2 c1 c2 d1 d2,
    sum_split M D a a1 a2 /\ sum_split M D b b1 b2 /\
    sum_split M D c c1 c2 /\ sum_split M D d d1 d2 /\
    exists us vs : nat -> er_carrier M,
      (forall i, i < 16 -> D (us i) /\ er_order M (us i) e /\
        D (vs i) /\ er_order M (vs i) f /\
        sum_product_piece M D
          (sum_four a1 a2 b1 b2 (i / 4)) (sum_four c1 c2 d1 d2 (i mod 4))
          (us i) (vs i) e f) /\
      sum_bounded_tree M D 4 us e /\ sum_bounded_tree M D 4 vs f.

Print Assumptions sum_pair_multiplication.
