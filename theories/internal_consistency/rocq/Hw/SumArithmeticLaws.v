(** Ordinary ordered partial-arithmetic interfaces for the SUM construction.
    In H the carrier is the subtype of its actual natural ordinals. In EA
    it is the carrier of its total relational model. No operation-totality
    or SUM-correctness premise is present in these records. *)
From Hw Require Import EARelationalSemantics.
Unset Implicit Arguments.

Record sum_basic_laws (M : ea_rel_structure) : Prop := {
  sum_eq_refl : forall a, er_equality M a a;
  sum_eq_sym : forall a b, er_equality M a b -> er_equality M b a;
  sum_eq_trans : forall a b c, er_equality M a b -> er_equality M b c -> er_equality M a c;
  sum_zero_exists : exists z, er_zero M z;
  sum_zero_proper : forall a b, er_equality M a b -> (er_zero M a <-> er_zero M b);
  sum_unary_proper : forall f a a' b b', er_equality M a a' -> er_equality M b b' ->
    (er_unary M f a b <-> er_unary M f a' b');
  sum_binary_proper : forall f a a' b b' c c', er_equality M a a' ->
    er_equality M b b' -> er_equality M c c' ->
    (er_binary M f a b c <-> er_binary M f a' b' c');
  sum_order_proper : forall a a' b b', er_equality M a a' -> er_equality M b b' ->
    (er_order M a b <-> er_order M a' b');
  sum_unary_unique : forall f a b c, er_unary M f a b -> er_unary M f a c -> er_equality M b c;
  sum_binary_unique : forall f a b c d, er_binary M f a b c -> er_binary M f a b d -> er_equality M c d;
  sum_order_refl : forall a, er_order M a a;
  sum_order_trans : forall a b c, er_order M a b -> er_order M b c -> er_order M a c;
  sum_order_antisym : forall a b, er_order M a b -> er_order M b a -> er_equality M a b;
  sum_order_total : forall a b, er_order M a b \/ er_order M b a;
  sum_zero_le : forall z a, er_zero M z -> er_order M z a;
  sum_le_zero : forall a z, er_zero M z -> er_order M a z -> er_zero M a;
  sum_successor_le : forall a b, er_successor M a b -> er_order M a b;
  sum_successor_strict : forall a b, er_successor M a b -> ~ er_order M b a;
  sum_successor_order : forall a b c, er_successor M b c ->
    (er_order M a c <-> er_order M a b \/ er_equality M a c);
  sum_predecessor : forall b, ~ er_zero M b -> exists a, er_successor M a b;
  sum_successor_below : forall a b, er_order M a b -> ~ er_equality M a b ->
    exists s, er_successor M a s /\ er_order M s b
}.

Record sum_add_laws (M : ea_rel_structure) : Prop := {
  sum_add_zero : forall a z c, er_zero M z ->
    (er_addition M a z c <-> er_equality M c a);
  sum_add_commutative : forall a b c, er_addition M a b c <-> er_addition M b a c;
  sum_add_associative : forall a b c z,
    (exists x, er_addition M a b x /\ er_addition M x c z) <->
    (exists y, er_addition M b c y /\ er_addition M a y z);
  sum_add_bounds : forall a b c, er_addition M a b c -> er_order M a c /\ er_order M b c;
  sum_add_cancel : forall a b c e, er_addition M a b c -> er_addition M a e c -> er_equality M b e;
  sum_add_order : forall a b c e v, er_addition M a b c -> er_addition M a e v ->
    (er_order M b e <-> er_order M c v);
  sum_add_interval : forall a c, er_order M a c -> exists b, er_addition M a b c;
  sum_add_decreasing : forall a b c j, er_addition M a b c -> er_order M j b ->
    exists v, er_order M v c /\ er_addition M a j v;
  sum_add_successor : forall a n b c, er_successor M n b ->
    (er_addition M a b c <-> exists r, er_addition M a n r /\ er_successor M r c)
}.

(** Adjacent halves are a bounded division lemma, independent of SUM. *)
Definition sum_halving_law (M : ea_rel_structure) : Prop :=
  forall a, exists u v, er_addition M u v a /\ (er_equality M u v \/ er_successor M u v).

Record sum_mul_laws (M : ea_rel_structure) : Prop := {
  sum_mul_zero : forall a z c, er_zero M z -> (er_multiplication M a z c <-> er_zero M c);
  sum_mul_commutative : forall a b c, er_multiplication M a b c <-> er_multiplication M b a c;
  sum_mul_distributive : forall a b c t z, er_addition M b c t ->
    (er_multiplication M a t z <-> exists u v,
      er_multiplication M a b u /\ er_multiplication M a c v /\ er_addition M u v z);
  sum_mul_bound : forall a b c, er_multiplication M a b c -> ~ er_zero M b -> er_order M a c;
  sum_mul_decreasing : forall a b c a' b', er_multiplication M a b c ->
    er_order M a' a -> er_order M b' b ->
    exists c', er_order M c' c /\ er_multiplication M a' b' c';
  sum_mul_successor : forall a n b c, er_successor M n b ->
    (er_multiplication M a b c <-> exists r, er_multiplication M a n r /\ er_addition M r a c)
}.

Record sum_exp_laws (M : ea_rel_structure) : Prop := {
  sum_exp_zero : forall b c, er_zero M b ->
    (er_exponent M b c <-> exists z, er_zero M z /\ er_successor M z c);
  sum_exp_successor : forall n b c, er_successor M n b ->
    (er_exponent M b c <-> exists r, er_exponent M n r /\ er_addition M r r c);
  sum_exp_index_successor : forall n b r, er_successor M n b -> er_exponent M n r -> er_order M b r
}.

Print Assumptions sum_basic_laws.
Print Assumptions sum_add_laws.
Print Assumptions sum_halving_law.
Print Assumptions sum_mul_laws.
Print Assumptions sum_exp_laws.
