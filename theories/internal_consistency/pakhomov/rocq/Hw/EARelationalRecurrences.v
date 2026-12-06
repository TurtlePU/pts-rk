(** The ten exact EA base laws imply relational recurrence equivalences.
    This constructive layer only uses graph totality and equality transport. *)
From Hw Require Import EARelationalSemantics EARelationalModelLaws.
Unset Implicit Arguments.

Lemma er_unary_output M (A : er_algebra M) f x y z :
  er_equality M y z -> er_unary M f x y -> er_unary M f x z.
Proof. intros E H. exact (proj1 (er_unary_proper M A f x x y z (er_eq_refl M A x) E) H). Qed.
Lemma er_binary_output M (A : er_algebra M) f x y z w :
  er_equality M z w -> er_binary M f x y z -> er_binary M f x y w.
Proof.
  intros E H. exact (proj1 (er_binary_proper M A f x x y y z w
    (er_eq_refl M A x) (er_eq_refl M A y) E) H).
Qed.

Theorem er_add_zero_iff M (A : er_algebra M) (B : er_base_laws M) x z r :
  er_zero M z -> (er_addition M x z r <-> er_equality M r x).
Proof.
  intro Hz. split; [exact (erb_add_zero M B x z r Hz)|]. intro E.
  destruct (er_binary_total M A 0 x z) as [q Hq].
  apply (er_binary_output M A 0 x z q r); [|exact Hq].
  exact (er_eq_trans M A q x r (erb_add_zero M B x z q Hz Hq) (er_eq_sym M A r x E)).
Qed.

Theorem er_add_successor_iff M (A : er_algebra M) (B : er_base_laws M) x n b q r :
  er_successor M n b -> er_addition M x n q ->
  (er_addition M x b r <-> er_successor M q r).
Proof.
  intros Hs Hq. split; intro Hr.
  - destruct (er_unary_total M A 0 q) as [v Hv].
    apply (er_unary_output M A 0 q v r); [|exact Hv].
    exact (er_eq_sym M A r v (erb_add_successor M B x n b q r v Hs Hq Hr Hv)).
  - destruct (er_binary_total M A 0 x b) as [v Hv].
    apply (er_binary_output M A 0 x b v r); [|exact Hv].
    exact (erb_add_successor M B x n b q v r Hs Hq Hv Hr).
Qed.

Theorem er_mul_zero_iff M (A : er_algebra M) (B : er_base_laws M) x z r :
  er_zero M z -> (er_multiplication M x z r <-> er_zero M r).
Proof.
  intro Hz. split; intro Hr.
  - apply (proj2 (er_zero_proper M A r z (erb_mul_zero M B x z r Hz Hr))), Hz.
  - destruct (er_binary_total M A 1 x z) as [q Hq].
    apply (er_binary_output M A 1 x z q r); [|exact Hq].
    exact (er_eq_trans M A q z r (erb_mul_zero M B x z q Hz Hq) (er_zero_unique M A z r Hz Hr)).
Qed.

Theorem er_mul_successor_iff M (A : er_algebra M) (B : er_base_laws M) x n b q r :
  er_successor M n b -> er_multiplication M x n q ->
  (er_multiplication M x b r <-> er_addition M q x r).
Proof.
  intros Hs Hq. split; intro Hr.
  - destruct (er_binary_total M A 0 q x) as [v Hv].
    apply (er_binary_output M A 0 q x v r); [|exact Hv].
    exact (er_eq_sym M A r v (erb_mul_successor M B x n b q r v Hs Hq Hr Hv)).
  - destruct (er_binary_total M A 1 x b) as [v Hv].
    apply (er_binary_output M A 1 x b v r); [|exact Hv].
    exact (erb_mul_successor M B x n b q v r Hs Hq Hv Hr).
Qed.

Theorem er_exp_zero_iff M (A : er_algebra M) (B : er_base_laws M) z r :
  er_zero M z -> (er_exponent M z r <-> er_successor M z r).
Proof.
  intro Hz. split; intro Hr.
  - destruct (er_unary_total M A 0 z) as [v Hv].
    apply (er_unary_output M A 0 z v r); [|exact Hv].
    exact (er_eq_sym M A r v (erb_exp_zero M B z v r Hz Hv Hr)).
  - destruct (er_unary_total M A 1 z) as [v Hv].
    apply (er_unary_output M A 1 z v r); [|exact Hv].
    exact (erb_exp_zero M B z r v Hz Hr Hv).
Qed.

Theorem er_exp_successor_iff M (A : er_algebra M) (B : er_base_laws M) n b q r :
  er_successor M n b -> er_exponent M n q ->
  (er_exponent M b r <-> er_addition M q q r).
Proof.
  intros Hs Hq. split; intro Hr.
  - destruct (er_binary_total M A 0 q q) as [v Hv].
    apply (er_binary_output M A 0 q q v r); [|exact Hv].
    exact (er_eq_sym M A r v (erb_exp_successor M B n b q r v Hs Hq Hr Hv)).
  - destruct (er_unary_total M A 1 b) as [v Hv].
    apply (er_unary_output M A 1 b v r); [|exact Hv].
    exact (erb_exp_successor M B n b q v r Hs Hq Hv Hr).
Qed.

Print Assumptions er_add_successor_iff.
Print Assumptions er_mul_successor_iff.
Print Assumptions er_exp_successor_iff.
