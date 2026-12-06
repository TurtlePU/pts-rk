(** Finite splitting arguments for the SUM addition and multiplication
    templates. Intermediate operation values are obtained from existing
    sums by exact associativity and interval decomposition. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Hw Require Import EARelationalSemantics SumArithmeticLaws SumAtomicArithmetic.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Fixpoint sum_tree M k (xs : nat -> er_carrier M) out : Prop :=
  match k with
  | 0 => er_equality M (xs 0) out
  | S j => exists u v, er_addition M u v out /\
      sum_tree M j xs u /\ sum_tree M j (fun i => xs (2^j+i)) v
  end.

Fixpoint sum_bounded_tree M D k (xs : nat -> er_carrier M) out : Prop :=
  match k with
  | 0 => er_equality M (xs 0) out
  | S j => exists u, D u /\ er_order M u out /\
      exists v, D v /\ er_order M v out /\ er_addition M u v out /\
        sum_bounded_tree M D j xs u /\ sum_bounded_tree M D j (fun i => xs (2^j+i)) v
  end.

Theorem sum_tree_bounded M (A : sum_add_laws M) D (HD : sum_downward M D) k xs out :
  D out -> (sum_tree M k xs out <-> sum_bounded_tree M D k xs out).
Proof.
  revert xs out. induction k as [|k IH]; intros xs out Hout; cbn [sum_tree sum_bounded_tree]; [reflexivity|].
  split.
  - intros [u [v [Huv [Hu Hv]]]]. destruct (sum_add_bounds M A u v out Huv) as [Huo Hvo].
    assert (HDu : D u) by exact (HD u out Hout Huo).
    assert (HDv : D v) by exact (HD v out Hout Hvo).
    exists u. repeat split; try assumption. exists v. repeat split; try assumption.
    + exact (proj1 (IH xs u HDu) Hu).
    + exact (proj1 (IH (fun i => xs (2^k+i)) v HDv) Hv).
  - intros [u [Hu [_ [v [Hv [_ [Huv [Hleft Hright]]]]]]]].
    exists u, v. repeat split; try assumption.
    + exact (proj2 (IH xs u Hu) Hleft).
    + exact (proj2 (IH (fun i => xs (2^k+i)) v Hv) Hright).
Qed.

Lemma sum_tree_one M (B : sum_basic_laws M) xs out :
  sum_tree M 1 xs out <-> er_addition M (xs 0) (xs 1) out.
Proof.
  cbn [sum_tree Nat.pow Nat.add]. split.
  - intros [u [v [Huv [Eu Ev]]]].
    apply (proj2 (sum_binary_proper M B 0 (xs 0) u (xs 1) v out out Eu Ev (sum_eq_refl M B out))). exact Huv.
  - intro H. exists (xs 0), (xs 1). repeat split; try assumption; apply sum_eq_refl, B.
Qed.

Lemma sum_tree_two M (B : sum_basic_laws M) xs out :
  sum_tree M 2 xs out <-> exists u v,
    er_addition M (xs 0) (xs 1) u /\ er_addition M (xs 2) (xs 3) v /\ er_addition M u v out.
Proof.
  change ((exists u v, er_addition M u v out /\ sum_tree M 1 xs u /\
    sum_tree M 1 (fun i => xs (2+i)) v) <-> exists u v,
      er_addition M (xs 0) (xs 1) u /\ er_addition M (xs 2) (xs 3) v /\ er_addition M u v out).
  setoid_rewrite (sum_tree_one M B). cbn [Nat.add]. split.
  - intros [u [v [Huv [Hu Hv]]]]. exists u, v. auto.
  - intros [u [v [Hu [Hv Huv]]]]. exists u, v. auto.
Qed.

Lemma sum_shuffle M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x y z :
  er_addition M a b x -> er_addition M c d y -> er_addition M x y z ->
  exists u v, er_addition M a c u /\ er_addition M b d v /\ er_addition M u v z.
Proof.
  intros Hab Hcd Hxy.
  destruct (proj1 (sum_add_associative M A a b y z) (ex_intro _ x (conj Hab Hxy))) as [w [Hby Haw]].
  destruct (proj2 (sum_add_associative M A b c d w) (ex_intro _ y (conj Hcd Hby))) as [r [Hbc Hrd]].
  destruct (proj1 (sum_add_associative M A c b d w)
    (ex_intro _ r (conj (proj1 (sum_add_commutative M A b c r) Hbc) Hrd))) as [v [Hbd Hcv]].
  destruct (proj2 (sum_add_associative M A a c v z) (ex_intro _ w (conj Hcv Haw))) as [u [Hac Huv]].
  exists u, v. auto.
Qed.

Lemma sum_shuffle_values M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x y u v z :
  er_addition M a b x -> er_addition M c d y ->
  er_addition M a c u -> er_addition M b d v ->
  (er_addition M x y z <-> er_addition M u v z).
Proof.
  intros Hab Hcd Hac Hbd. split.
  - intro Hxy. destruct (sum_shuffle M B A a b c d x y z Hab Hcd Hxy) as [p [q [Hap [Hbq Hpq]]]].
    exact (proj1 (sum_binary_proper M B 0 p u q v z z
      (sum_add_unique M B a c p u Hap Hac) (sum_add_unique M B b d q v Hbq Hbd)
      (sum_eq_refl M B z)) Hpq).
  - intro Huv. destruct (sum_shuffle M B A a c b d u v z Hac Hbd Huv) as [p [q [Hap [Hcq Hpq]]]].
    exact (proj1 (sum_binary_proper M B 0 p x q y z z
      (sum_add_unique M B a b p x Hap Hab) (sum_add_unique M B c d q y Hcq Hcd)
      (sum_eq_refl M B z)) Hpq).
Qed.

Theorem sum_refinement M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x :
  er_addition M a b x -> er_addition M c d x ->
  exists a1 a2 b1 b2, er_addition M a1 a2 a /\ er_addition M b1 b2 b /\
    er_addition M a1 b1 c /\ er_addition M a2 b2 d.
Proof.
  intros Hab Hcd. destruct (sum_zero_exists M B) as [z Hz].
  destruct (sum_order_total M B a c) as [Hac|Hca].
  - destruct (sum_add_interval M A a c Hac) as [t Hat].
    pose proof (sum_equal_difference M B A a b c d x t Hab Hcd Hat) as Hdt.
    exists a, z, t, d. repeat split.
    + apply (proj2 (sum_add_zero M A a z a Hz)), sum_eq_refl, B.
    + exact (proj1 (sum_add_commutative M A d t b) Hdt).
    + exact Hat.
    + apply (proj1 (sum_add_commutative M A d z d)).
      apply (proj2 (sum_add_zero M A d z d Hz)), sum_eq_refl, B.
  - destruct (sum_add_interval M A c a Hca) as [t Hct].
    pose proof (sum_equal_difference M B A c d a b x t Hcd Hab Hct) as Hbt.
    exists c, t, z, b. repeat split.
    + exact Hct.
    + apply (proj1 (sum_add_commutative M A b z b)).
      apply (proj2 (sum_add_zero M A b z b Hz)), sum_eq_refl, B.
    + apply (proj2 (sum_add_zero M A c z c Hz)), sum_eq_refl, B.
    + exact (proj1 (sum_add_commutative M A b t d) Hbt).
Qed.

Definition sum_four {X : Type} (a b c d : X) i :=
  match i with 0 => a | 1 => b | 2 => c | _ => d end.

Definition sum_split M D a u v :=
  D u /\ er_order M u a /\ D v /\ er_order M v a /\ er_addition M u v a.

Lemma sum_split_bounded M (A : sum_add_laws M) D (HD : sum_downward M D) a u v :
  D a -> er_addition M u v a -> sum_split M D a u v.
Proof.
  intros Ha Huv. destruct (sum_add_bounds M A u v a Huv) as [Hua Hva].
  repeat split; try assumption; [exact (HD u a Ha Hua)|exact (HD v a Ha Hva)].
Qed.

Definition sum_pair_addition M D a b c d e f :=
  exists a1 a2 b1 b2 c1 c2 d1 d2,
    sum_split M D a a1 a2 /\ sum_split M D b b1 b2 /\
    sum_split M D c c1 c2 /\ sum_split M D d d1 d2 /\
    sum_bounded_tree M D 2 (sum_four a1 b1 c1 d1) e /\
    sum_bounded_tree M D 2 (sum_four a2 b2 c2 d2) f.

Theorem sum_addition_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    D (HD : sum_downward M D) a b c d e f x y z :
  D a -> D b -> D c -> D d -> D e -> D f ->
  er_addition M a b x -> er_addition M c d y -> er_addition M e f z ->
  (er_addition M x y z <-> sum_pair_addition M D a b c d e f).
Proof.
  intros Ha Hb Hc Hd He Hf Hab Hcd Hef. split.
  - intro Hxy. destruct (sum_refinement M B A x y e f z Hxy Hef)
      as [x1 [x2 [y1 [y2 [Hxx [Hyy [He12 Hf12]]]]]]].
    destruct (sum_refinement M B A a b x1 x2 x Hab Hxx)
      as [a1 [a2 [b1 [b2 [Ha12 [Hb12 [Hx1 Hx2]]]]]]].
    destruct (sum_refinement M B A c d y1 y2 y Hcd Hyy)
      as [c1 [c2 [d1 [d2 [Hc12 [Hd12 [Hy1 Hy2]]]]]]].
    exists a1, a2, b1, b2, c1, c2, d1, d2.
    split; [exact (sum_split_bounded M A D HD a a1 a2 Ha Ha12)|].
    split; [exact (sum_split_bounded M A D HD b b1 b2 Hb Hb12)|].
    split; [exact (sum_split_bounded M A D HD c c1 c2 Hc Hc12)|].
    split; [exact (sum_split_bounded M A D HD d d1 d2 Hd Hd12)|]. split.
    + apply (proj1 (sum_tree_bounded M A D HD 2 _ e He)). apply (proj2 (sum_tree_two M B _ e)).
      exists x1, y1. exact (conj Hx1 (conj Hy1 He12)).
    + apply (proj1 (sum_tree_bounded M A D HD 2 _ f Hf)). apply (proj2 (sum_tree_two M B _ f)).
      exists x2, y2. exact (conj Hx2 (conj Hy2 Hf12)).
  - intros [a1 [a2 [b1 [b2 [c1 [c2 [d1 [d2 [Ha12 [Hb12 [Hc12 [Hd12 [Het Hft]]]]]]]]]]]]].
    destruct Ha12 as [_ [_ [_ [_ Ha12]]]], Hb12 as [_ [_ [_ [_ Hb12]]]],
      Hc12 as [_ [_ [_ [_ Hc12]]]], Hd12 as [_ [_ [_ [_ Hd12]]]].
    destruct (proj1 (sum_tree_two M B _ e) (proj2 (sum_tree_bounded M A D HD 2 _ e He) Het))
      as [x1 [y1 [Hx1 [Hy1 Hxy1]]]].
    destruct (proj1 (sum_tree_two M B _ f) (proj2 (sum_tree_bounded M A D HD 2 _ f Hf) Hft))
      as [x2 [y2 [Hx2 [Hy2 Hxy2]]]].
    pose proof (proj1 (sum_shuffle_values M B A a1 a2 b1 b2 a b x1 x2 x Ha12 Hb12 Hx1 Hx2) Hab) as Hx12.
    pose proof (proj1 (sum_shuffle_values M B A c1 c2 d1 d2 c d y1 y2 y Hc12 Hd12 Hy1 Hy2) Hcd) as Hy12.
    exact (proj1 (sum_shuffle_values M B A x1 y1 x2 y2 e f x y z Hxy1 Hxy2 Hx12 Hy12) Hef).
Qed.

Print Assumptions sum_tree_bounded.
Print Assumptions sum_refinement.
Print Assumptions sum_addition_adequate.
