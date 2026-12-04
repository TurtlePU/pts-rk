(** Exact bounded witnesses for SUM multiplication, including both directions
    of definedness. The only choice made is an explicitly finite recursion. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import EARelationalSemantics SumArithmeticLaws SumAtomicArithmetic
  SumFiniteArithmetic SumTreeArithmetic SumMultiplicationBounds SumMultiplicationWitnesses.
Unset Implicit Arguments.
Local Open Scope nat_scope.

Lemma sum_tree_leaf_bound M (B : sum_basic_laws M) (A : sum_add_laws M) k xs out :
  sum_tree M k xs out -> forall i, i < 2^k -> er_order M (xs i) out.
Proof.
  revert xs out. induction k as [|k IH]; intros xs out Htree i Hi.
  - assert (Ei : i=0) by (cbn in Hi; lia). subst i.
    exact (proj1 (sum_order_proper M B (xs 0) (xs 0) (xs 0) out
      (sum_eq_refl M B (xs 0)) Htree) (sum_order_refl M B (xs 0))).
  - destruct Htree as [l [r [Hlr [Hl Hr]]]]. destruct (sum_add_bounds M A l r out Hlr) as [Hlo Hro].
    destruct (Nat.lt_ge_cases i (2^k)) as [Hsmall|Hlarge].
    + exact (sum_order_trans M B (xs i) l out (IH xs l Hl i Hsmall) Hlo).
    + assert (Hindex : i-2^k < 2^k) by (cbn [Nat.pow] in Hi; lia).
      pose proof (IH (fun j => xs (2^k+j)) r Hr (i-2^k) Hindex) as Hbelow.
      cbn beta in Hbelow.
      replace (2^k+(i-2^k)) with i in Hbelow by lia.
      exact (sum_order_trans M B (xs i) r out Hbelow Hro).
Qed.

Lemma sum_four_half_bound M (B : sum_basic_laws M) (A : sum_add_laws M) a1 a2 b1 b2 u v :
  er_addition M a1 b1 u -> er_addition M a2 b2 v -> er_order M u v ->
  forall i, i < 4 -> er_order M (sum_four a1 a2 b1 b2 i) v.
Proof.
  intros Hu Hv Huv i Hi. destruct i as [|[|[|[|i]]]]; cbn [sum_four]; try lia.
  - exact (sum_order_trans M B a1 u v (proj1 (sum_add_bounds M A a1 b1 u Hu)) Huv).
  - exact (proj1 (sum_add_bounds M A a2 b2 v Hv)).
  - exact (sum_order_trans M B b1 u v (proj2 (sum_add_bounds M A a1 b1 u Hu)) Huv).
  - exact (proj2 (sum_add_bounds M A a2 b2 v Hv)).
Qed.

Lemma sum_four_divmod i j : j < 4 -> (4*i+j)/4 = i /\ (4*i+j) mod 4 = j.
Proof.
  intro Hj. pose proof (Nat.div_mod (4*i+j) 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound (4*i+j) 4 ltac:(lia)). lia.
Qed.

Lemma sum_sixteen_indices n : n < 16 -> n/4 < 4 /\ n mod 4 < 4 /\ 4*(n/4)+n mod 4 = n.
Proof.
  intro Hn. pose proof (Nat.div_mod n 4 ltac:(lia)).
  pose proof (Nat.mod_upper_bound n 4 ltac:(lia)). lia.
Qed.

Lemma sum_finite_choice {X : Type} (default : X) n (P : nat -> X -> Prop) :
  (forall i, i < n -> exists x, P i x) -> exists values, forall i, i < n -> P i (values i).
Proof.
  induction n as [|n IH]; intro H.
  - exists (fun _ => default). intros i Hi. lia.
  - destruct (IH ltac:(intros i Hi; apply H; lia)) as [values Hvalues].
    destruct (H n ltac:(lia)) as [x Hx]. exists (fun i => if i =? n then x else values i).
    intros i Hi. destruct (Nat.eq_dec i n) as [->|Hne].
    + now rewrite Nat.eqb_refl.
    + assert (E : (i =? n)=false) by (apply Nat.eqb_neq; exact Hne).
      rewrite E. apply Hvalues. lia.
Qed.

Lemma sum_product_below M (B : sum_basic_laws M) (Mul : sum_mul_laws M) a b c u v w :
  er_multiplication M a b c -> er_order M u a -> er_order M v b ->
  er_multiplication M u v w -> er_order M w c.
Proof.
  intros Habc Hua Hvb Huvw.
  destruct (sum_mul_decreasing M Mul a b c u v Habc Hua Hvb) as [q [Hqc Huvq]].
  pose proof (sum_mul_unique M B u v w q Huvw Huvq) as Ewq.
  exact (proj2 (sum_order_proper M B w q c c Ewq (sum_eq_refl M B c)) Hqc).
Qed.

Theorem sum_multiplication_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    (Mul : sum_mul_laws M) (Half : sum_halving_law M)
    (classic : forall P : Prop, ~ ~ P -> P) D (HD : sum_downward M D)
    a b c d e f x y z :
  D a -> D b -> D c -> D d -> D e -> D f ->
  er_addition M a b x -> er_addition M c d y -> er_addition M e f z ->
  (er_multiplication M x y z <-> sum_pair_multiplication M D a b c d e f).
Proof.
  intros Ha Hb Hc Hd He Hf Hab Hcd Hef. split.
  - intro Hmul. destruct (Half x) as [u [v [Huv Hadj]]].
    destruct (Half y) as [w [t [Hwt Hwtadj]]].
    destruct (sum_refinement M B A a b u v x Hab Huv)
      as [a1 [a2 [b1 [b2 [Ha12 [Hb12 [Hul Hvr]]]]]]].
    destruct (sum_refinement M B A c d w t y Hcd Hwt)
      as [c1 [c2 [d1 [d2 [Hc12 [Hd12 [Hwl Htr]]]]]]].
    assert (Hxtree : sum_tree M 2 (sum_four a1 a2 b1 b2) x).
    { apply (proj2 (sum_tree_two M B _ x)). exists a, b. exact (conj Ha12 (conj Hb12 Hab)). }
    assert (Hytree : sum_tree M 2 (sum_four c1 c2 d1 d2) y).
    { apply (proj2 (sum_tree_two M B _ y)). exists c, d. exact (conj Hc12 (conj Hd12 Hcd)). }
    destruct (sum_tree_products M B Mul 2 2 (sum_four a1 a2 b1 b2) (sum_four c1 c2 d1 d2)
      x y z Hxtree Hytree Hmul) as [ps [Hproducts Hptree]].
    assert (Hproducts_flat : forall i, i<16 -> er_multiplication M
      (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4)) (ps i)).
    { intros i Hi. destruct (sum_sixteen_indices i Hi) as [Hrow [Hcol Hindex]].
      specialize (Hproducts (i/4) (i mod 4) Hrow Hcol).
      change (er_multiplication M (sum_four a1 a2 b1 b2 (i/4))
        (sum_four c1 c2 d1 d2 (i mod 4)) (ps (4*(i/4)+i mod 4))) in Hproducts.
      now rewrite Hindex in Hproducts. }
    destruct (sum_mul_decreasing M Mul x y z v t Hmul
      (proj2 (sum_add_bounds M A u v x Huv)) (proj2 (sum_add_bounds M A w t y Hwt))) as [q [_ Hvtq]].
    pose proof (sum_half_product_bound M B A Mul classic u v w t x y z e f q
      Huv Hadj Hwt Hwtadj Hmul Hef Hvtq) as Hqbound.
    destruct (sum_tree_refinement M B A 4 ps z e f Hptree Hef) as [us [vs [Hsplit [Hutree Hvtree]]]].
    exists a1, a2, b1, b2, c1, c2, d1, d2.
    split; [exact (sum_split_bounded M A D HD a a1 a2 Ha Ha12)|].
    split; [exact (sum_split_bounded M A D HD b b1 b2 Hb Hb12)|].
    split; [exact (sum_split_bounded M A D HD c c1 c2 Hc Hc12)|].
    split; [exact (sum_split_bounded M A D HD d d1 d2 Hd Hd12)|].
    exists us, vs. split.
    + intros i Hi.
      pose proof (sum_tree_leaf_bound M B A 4 us e Hutree i Hi) as Huie.
      pose proof (sum_tree_leaf_bound M B A 4 vs f Hvtree i Hi) as Hvif.
      split; [exact (HD (us i) e He Huie)|]. split; [exact Huie|].
      split; [exact (HD (vs i) f Hf Hvif)|]. split; [exact Hvif|].
      destruct (sum_sixteen_indices i Hi) as [Hrow [Hcol _]].
      pose proof (sum_product_below M B Mul v t q
        (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4)) (ps i)
        Hvtq (sum_four_half_bound M B A a1 a2 b1 b2 u v Hul Hvr (sum_adjacent_le M B u v Hadj) (i/4) Hrow)
        (sum_four_half_bound M B A c1 c2 d1 d2 w t Hwl Htr (sum_adjacent_le M B w t Hwtadj) (i mod 4) Hcol)
        (Hproducts_flat i Hi)) as Hpiq.
      destruct Hqbound as [Hqe|Hqf].
      * left. exists (ps i). pose proof (sum_order_trans M B (ps i) q e Hpiq Hqe) as Hpie.
        split; [exact (HD (ps i) e He Hpie)|]. split; [exact Hpie|].
        split; [exact (Hproducts_flat i Hi)|exact (Hsplit i Hi)].
      * right. exists (ps i). pose proof (sum_order_trans M B (ps i) q f Hpiq Hqf) as Hpif.
        split; [exact (HD (ps i) f Hf Hpif)|]. split; [exact Hpif|].
        split; [exact (Hproducts_flat i Hi)|exact (Hsplit i Hi)].
    + split; [exact (proj1 (sum_tree_bounded M A D HD 4 us e He) Hutree)|
        exact (proj1 (sum_tree_bounded M A D HD 4 vs f Hf) Hvtree)].
  - intros [a1 [a2 [b1 [b2 [c1 [c2 [d1 [d2 [Ha12 [Hb12 [Hc12 [Hd12 [us [vs [Hpieces [Hut Hvt]]]]]]]]]]]]]]]].
    destruct Ha12 as [_ [_ [_ [_ Ha12]]]], Hb12 as [_ [_ [_ [_ Hb12]]]],
      Hc12 as [_ [_ [_ [_ Hc12]]]], Hd12 as [_ [_ [_ [_ Hd12]]]].
    assert (Hchoose : forall i, i<16 -> exists p, er_multiplication M
      (sum_four a1 a2 b1 b2 (i/4)) (sum_four c1 c2 d1 d2 (i mod 4)) p /\ er_addition M (us i) (vs i) p).
    { intros i Hi. destruct (Hpieces i Hi) as [_ [_ [_ [_ Hp]]]].
      destruct Hp as [[p [_ [_ [Hmul Hsum]]]]|[p [_ [_ [Hmul Hsum]]]]]; exists p; auto. }
    destruct (sum_finite_choice (er_default M) 16 _ Hchoose) as [ps Hps].
    assert (Hptree : sum_tree M 4 ps z).
    { apply (sum_tree_combine M B A 4 ps us vs e f z); [intros i Hi; exact (proj2 (Hps i Hi))| | |exact Hef].
      - exact (proj2 (sum_tree_bounded M A D HD 4 us e He) Hut).
      - exact (proj2 (sum_tree_bounded M A D HD 4 vs f Hf) Hvt). }
    apply (sum_tree_products_reverse M B Mul 2 2 (sum_four a1 a2 b1 b2) (sum_four c1 c2 d1 d2) ps x y z).
    + intros i j Hi Hj. change (i<4) in Hi. change (j<4) in Hj.
      pose proof (proj1 (Hps (4*i+j) ltac:(lia))) as Hp.
      destruct (sum_four_divmod i j Hj) as [Hdiv Hmod]. rewrite Hdiv, Hmod in Hp. exact Hp.
    + apply (proj2 (sum_tree_two M B _ x)). exists a, b. exact (conj Ha12 (conj Hb12 Hab)).
    + apply (proj2 (sum_tree_two M B _ y)). exists c, d. exact (conj Hc12 (conj Hd12 Hcd)).
    + exact Hptree.
Qed.

Print Assumptions sum_finite_choice.
Print Assumptions sum_tree_leaf_bound.
Print Assumptions sum_multiplication_adequate.
