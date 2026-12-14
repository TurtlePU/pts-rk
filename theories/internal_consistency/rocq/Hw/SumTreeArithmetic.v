(** Finite, balanced-tree refinement and distributivity. The inductions in
    this file are on the externally fixed depth of a displayed SUM formula. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import EARelationalSemantics SumArithmeticLaws SumAtomicArithmetic SumFiniteArithmetic.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma sum_tree_ext M k xs ys out :
  (forall i, i < 2^k -> xs i = ys i) -> (sum_tree M k xs out <-> sum_tree M k ys out).
Proof.
  revert xs ys out. induction k as [|k IH]; intros xs ys out E; cbn [sum_tree].
  - rewrite (E 0 ltac:(cbn; lia)). reflexivity.
  - assert (El : forall i, i < 2^k -> xs i = ys i) by (intros i Hi; apply E; cbn [Nat.pow]; lia).
    assert (Er : forall i, i < 2^k -> xs (2^k+i) = ys (2^k+i)) by
      (intros i Hi; apply E; cbn [Nat.pow]; lia).
    split; intros [u [v [Huv [Hu Hv]]]]; exists u, v; split; [exact Huv| |exact Huv|]; split.
    + exact (proj1 (IH xs ys u El) Hu).
    + exact (proj1 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) v Er) Hv).
    + exact (proj2 (IH xs ys u El) Hu).
    + exact (proj2 (IH (fun i => xs (2^k+i)) (fun i => ys (2^k+i)) v Er) Hv).
Qed.

Definition sum_join {X : Type} k (left right : nat -> X) i :=
  if i <? 2^k then left i else right (i-2^k).

Lemma sum_join_left {X : Type} k (left right : nat -> X) i : i < 2^k -> sum_join k left right i = left i.
Proof. intro H. unfold sum_join. apply Nat.ltb_lt in H. now rewrite H. Qed.
Lemma sum_join_right {X : Type} k (left right : nat -> X) i :
  sum_join k left right (2^k+i) = right i.
Proof.
  unfold sum_join. assert (H : (2^k+i <? 2^k) = false) by (apply Nat.ltb_ge; lia).
  rewrite H. f_equal. lia.
Qed.

Lemma sum_tree_join M k left right u v out :
  sum_tree M k left u -> sum_tree M k right v -> er_addition M u v out ->
  sum_tree M (S k) (sum_join k left right) out.
Proof.
  intros Hl Hr Huv. exists u, v. split; [exact Huv|]. split.
  - apply (proj2 (sum_tree_ext M k (sum_join k left right) left u
      (fun i Hi => sum_join_left k left right i Hi))). exact Hl.
  - apply (proj2 (sum_tree_ext M k (fun i => sum_join k left right (2^k+i)) right v
      (fun i _ => sum_join_right k left right i))). exact Hr.
Qed.

Theorem sum_tree_refinement M (B : sum_basic_laws M) (A : sum_add_laws M) k xs out c d :
  sum_tree M k xs out -> er_addition M c d out ->
  exists us vs, (forall i, i < 2^k -> er_addition M (us i) (vs i) (xs i)) /\
    sum_tree M k us c /\ sum_tree M k vs d.
Proof.
  revert xs out c d. induction k as [|k IH]; intros xs out c d Htree Hcd.
  - exists (fun _ => c), (fun _ => d). split.
    + intros i Hi. assert (Ei : i=0) by (cbn in Hi; lia). subst i.
      exact (sum_add_output M B c d out (xs 0) (sum_eq_sym M B (xs 0) out Htree) Hcd).
    + split; apply sum_eq_refl, B.
  - destruct Htree as [l [r [Hlr [Hl Hr]]]].
    destruct (sum_refinement M B A l r c d out Hlr Hcd) as [l1 [l2 [r1 [r2 [Hls [Hrs [Hc Hd]]]]]]].
    destruct (IH xs l l1 l2 Hl Hls) as [ul [vl [Hlsplit [Hul Hvl]]]].
    destruct (IH (fun i => xs (2^k+i)) r r1 r2 Hr Hrs) as [ur [vr [Hrsplit [Hur Hvr]]]].
    exists (sum_join k ul ur), (sum_join k vl vr). split.
    + intros i Hi. destruct (Nat.lt_ge_cases i (2^k)) as [Hsmall|Hlarge].
      * rewrite !sum_join_left by exact Hsmall. apply Hlsplit, Hsmall.
      * replace i with (2^k+(i-2^k)) at 1 2 3 by lia.
        rewrite !sum_join_right. apply Hrsplit. cbn [Nat.pow] in Hi. lia.
    + split; [exact (sum_tree_join M k ul ur l1 r1 c Hul Hur Hc)|
        exact (sum_tree_join M k vl vr l2 r2 d Hvl Hvr Hd)].
Qed.

Theorem sum_tree_combine M (B : sum_basic_laws M) (A : sum_add_laws M) k xs us vs c d out :
  (forall i, i < 2^k -> er_addition M (us i) (vs i) (xs i)) ->
  sum_tree M k us c -> sum_tree M k vs d -> er_addition M c d out -> sum_tree M k xs out.
Proof.
  revert xs us vs c d out. induction k as [|k IH]; intros xs us vs c d out Hsplit Hu Hv Hcd.
  - cbn [sum_tree] in *. pose proof (Hsplit 0 ltac:(cbn; lia)) as H0.
    pose proof (proj1 (sum_binary_proper M B 0 (us 0) c (vs 0) d (xs 0) (xs 0)
      Hu Hv (sum_eq_refl M B (xs 0))) H0) as Hcd0.
    exact (sum_add_unique M B c d (xs 0) out Hcd0 Hcd).
  - destruct Hu as [ul [ur [Hur [Hul Huright]]]], Hv as [vl [vr [Hvr [Hvl Hvright]]]].
    destruct (sum_shuffle M B A ul ur vl vr c d out Hur Hvr Hcd) as [l [r [Hl [Hr Hlr]]]].
    exists l, r. split; [exact Hlr|]. split.
    + apply (IH xs us vs ul vl l); try assumption. intros i Hi. apply Hsplit. cbn [Nat.pow]. lia.
    + apply (IH (fun i => xs (2^k+i)) (fun i => us (2^k+i)) (fun i => vs (2^k+i)) ur vr r);
        try assumption. intros i Hi. apply Hsplit. cbn [Nat.pow]. lia.
Qed.

Theorem sum_tree_scale M (B : sum_basic_laws M) (Mul : sum_mul_laws M) k a xs x z :
  sum_tree M k xs x -> er_multiplication M a x z ->
  exists ps, (forall i, i < 2^k -> er_multiplication M a (xs i) (ps i)) /\ sum_tree M k ps z.
Proof.
  revert xs x z. induction k as [|k IH]; intros xs x z Htree Hmul.
  - exists (fun _ => z). split.
    + intros i Hi. assert (Ei : i=0) by (cbn in Hi; lia). subst i.
      exact (proj2 (sum_binary_proper M B 1 a a (xs 0) x z z (sum_eq_refl M B a) Htree (sum_eq_refl M B z)) Hmul).
    + apply sum_eq_refl, B.
  - destruct Htree as [l [r [Hlr [Hl Hr]]]].
    destruct (proj1 (sum_mul_distributive M Mul a l r x z Hlr) Hmul) as [u [v [Hu [Hv Huv]]]].
    destruct (IH xs l u Hl Hu) as [pl [Hpl Hlt]].
    destruct (IH (fun i => xs (2^k+i)) r v Hr Hv) as [pr [Hpr Hrt]].
    exists (sum_join k pl pr). split.
    + intros i Hi. destruct (Nat.lt_ge_cases i (2^k)) as [Hsmall|Hlarge].
      * rewrite sum_join_left by exact Hsmall. apply Hpl, Hsmall.
      * replace i with (2^k+(i-2^k)) at 1 2 by lia. rewrite sum_join_right.
        apply Hpr. cbn [Nat.pow] in Hi. lia.
    + exact (sum_tree_join M k pl pr u v z Hlt Hrt Huv).
Qed.

Lemma sum_pow_positive k : 0 < 2^k.
Proof. pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia. Qed.

Theorem sum_tree_products M (B : sum_basic_laws M) (Mul : sum_mul_laws M) k l xs ys x y z :
  sum_tree M k xs x -> sum_tree M l ys y -> er_multiplication M x y z ->
  exists ps, (forall i j, i < 2^k -> j < 2^l ->
    er_multiplication M (xs i) (ys j) (ps (2^l*i+j))) /\ sum_tree M (k+l) ps z.
Proof.
  revert xs x z. induction k as [|k IH]; intros xs x z Hx Hy Hmul.
  - pose proof (proj2 (sum_binary_proper M B 1 (xs 0) x y y z z Hx
      (sum_eq_refl M B y) (sum_eq_refl M B z)) Hmul) as Hmul0.
    destruct (sum_tree_scale M B Mul l (xs 0) ys y z Hy Hmul0) as [ps [Hps Hpt]].
    exists ps. split; [|exact Hpt]. intros i j Hi Hj. assert (Ei : i=0) by (cbn in Hi; lia).
    subst i. replace (2^l*0+j) with j by lia. apply Hps, Hj.
  - destruct Hx as [xl [xr [Hlr [Hxl Hxr]]]].
    destruct (proj1 (sum_mul_distributive M Mul y xl xr x z Hlr)
      (proj1 (sum_mul_commutative M Mul x y z) Hmul)) as [zl [zr [Hzl [Hzr Hz]]]].
    destruct (IH xs xl zl Hxl Hy (proj1 (sum_mul_commutative M Mul y xl zl) Hzl)) as [pl [Hpl Hplt]].
    destruct (IH (fun i => xs (2^k+i)) xr zr Hxr Hy
      (proj1 (sum_mul_commutative M Mul y xr zr) Hzr)) as [pr [Hpr Hprt]].
    exists (sum_join (k+l) pl pr). split.
    + intros i j Hi Hj. destruct (Nat.lt_ge_cases i (2^k)) as [Hsmall|Hlarge].
      * rewrite sum_join_left; [apply Hpl; assumption|].
        rewrite Nat.pow_add_r. pose proof (sum_pow_positive l). nia.
      * assert (Eindex : 2^l*i+j = 2^(k+l)+(2^l*(i-2^k)+j)).
        { rewrite Nat.pow_add_r. nia. }
        rewrite Eindex, sum_join_right.
        replace i with (2^k+(i-2^k)) at 1 by lia. apply Hpr; [|exact Hj].
        cbn [Nat.pow] in Hi. lia.
    + change (sum_tree M (S (k+l)) (sum_join (k+l) pl pr) z).
      exact (sum_tree_join M (k+l) pl pr zl zr z Hplt Hprt Hz).
Qed.

Theorem sum_tree_scale_reverse M (B : sum_basic_laws M) (Mul : sum_mul_laws M) k a xs ps x z :
  (forall i, i < 2^k -> er_multiplication M a (xs i) (ps i)) ->
  sum_tree M k xs x -> sum_tree M k ps z -> er_multiplication M a x z.
Proof.
  revert xs ps x z. induction k as [|k IH]; intros xs ps x z Hmul Hx Hz.
  - exact (proj1 (sum_binary_proper M B 1 a a (xs 0) x (ps 0) z
      (sum_eq_refl M B a) Hx Hz) (Hmul 0 ltac:(cbn; lia))).
  - destruct Hx as [xl [xr [Hxr [Hxl Hxright]]]], Hz as [zl [zr [Hzr [Hzl Hzright]]]].
    apply (proj2 (sum_mul_distributive M Mul a xl xr x z Hxr)). exists zl, zr. split.
    + apply (IH xs ps xl zl); try assumption. intros i Hi. apply Hmul. cbn [Nat.pow]. lia.
    + split; [|exact Hzr].
      apply (IH (fun i => xs (2^k+i)) (fun i => ps (2^k+i)) xr zr); try assumption.
      intros i Hi. apply Hmul. cbn [Nat.pow]. lia.
Qed.

Theorem sum_tree_products_reverse M (B : sum_basic_laws M) (Mul : sum_mul_laws M)
    k l xs ys ps x y z :
  (forall i j, i < 2^k -> j < 2^l -> er_multiplication M (xs i) (ys j) (ps (2^l*i+j))) ->
  sum_tree M k xs x -> sum_tree M l ys y -> sum_tree M (k+l) ps z -> er_multiplication M x y z.
Proof.
  revert xs ps x z. induction k as [|k IH]; intros xs ps x z Hmul Hx Hy Hz.
  - assert (H0 : er_multiplication M (xs 0) y z).
    { apply (sum_tree_scale_reverse M B Mul l (xs 0) ys ps y z); try assumption.
      intros j Hj. specialize (Hmul 0 j ltac:(cbn; lia) Hj).
      replace (2^l*0+j) with j in Hmul by lia. exact Hmul. }
    exact (proj1 (sum_binary_proper M B 1 (xs 0) x y y z z Hx (sum_eq_refl M B y) (sum_eq_refl M B z)) H0).
  - destruct Hx as [xl [xr [Hxr [Hxl Hxright]]]].
    change (sum_tree M (S (k+l)) ps z) in Hz.
    destruct Hz as [zl [zr [Hzr [Hzl Hzright]]]].
    apply (proj2 (sum_mul_commutative M Mul x y z)).
    apply (proj2 (sum_mul_distributive M Mul y xl xr x z Hxr)). exists zl, zr. split.
    + apply (proj1 (sum_mul_commutative M Mul xl y zl)).
      apply (IH xs ps xl zl); try assumption. intros i j Hi Hj. apply Hmul; [|exact Hj]. cbn [Nat.pow]. lia.
    + split; [|exact Hzr]. apply (proj1 (sum_mul_commutative M Mul xr y zr)).
      apply (IH (fun i => xs (2^k+i)) (fun i => ps (2^(k+l)+i)) xr zr); try assumption.
      intros i j Hi Hj.
      replace (2^(k+l)+(2^l*i+j)) with (2^l*(2^k+i)+j) by (rewrite Nat.pow_add_r; nia).
      apply Hmul; [|exact Hj]. cbn [Nat.pow]. lia.
Qed.

Print Assumptions sum_tree_refinement.
Print Assumptions sum_tree_combine.
Print Assumptions sum_tree_scale.
Print Assumptions sum_tree_products.
Print Assumptions sum_tree_products_reverse.
