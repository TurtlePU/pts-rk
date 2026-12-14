(** The finite size argument for the SUM multiplication formula. Adjacent
    halves include the zero and unit cases explicitly. *)
From Hw Require Import EARelationalSemantics SumArithmeticLaws SumAtomicArithmetic
  SumFiniteArithmetic SumTreeArithmetic.
Unset Implicit Arguments.

Lemma sum_mul_output M (B : sum_basic_laws M) a b c d :
  er_equality M c d -> er_multiplication M a b c -> er_multiplication M a b d.
Proof.
  intros E H. exact (proj1 (sum_binary_proper M B 1 a a b b c d
    (sum_eq_refl M B a) (sum_eq_refl M B b) E) H).
Qed.
Lemma sum_mul_left M (B : sum_basic_laws M) a e b c :
  er_equality M a e -> er_multiplication M a b c -> er_multiplication M e b c.
Proof.
  intros E H. exact (proj1 (sum_binary_proper M B 1 a e b b c c
    E (sum_eq_refl M B b) (sum_eq_refl M B c)) H).
Qed.
Lemma sum_mul_unique M (B : sum_basic_laws M) a b c d :
  er_multiplication M a b c -> er_multiplication M a b d -> er_equality M c d.
Proof. apply (sum_binary_unique M B 1). Qed.

Lemma sum_add_left_zero M (A : sum_add_laws M) z b c :
  er_zero M z -> er_addition M z b c -> er_equality M c b.
Proof.
  intros Hz H. exact (proj1 (sum_add_zero M A b z c Hz) (proj1 (sum_add_commutative M A z b c) H)).
Qed.

Lemma sum_mul_left_one M (B : sum_basic_laws M) (A : sum_add_laws M) (Mul : sum_mul_laws M) a b c :
  sum_one_value M a -> er_multiplication M a b c -> er_equality M c b.
Proof.
  intros [z [Hz Hza]] Hmul.
  destruct (proj1 (sum_mul_successor M Mul b z a c Hza)
    (proj1 (sum_mul_commutative M Mul a b c) Hmul)) as [r [Hr Hsum]].
  apply (sum_add_left_zero M A r b c); [|exact Hsum].
  exact (proj1 (sum_mul_zero M Mul b z r Hz) Hr).
Qed.

Lemma sum_adjacent_le M (B : sum_basic_laws M) a b :
  (er_equality M a b \/ er_successor M a b) -> er_order M a b.
Proof.
  intros [E|H].
  - exact (proj1 (sum_order_proper M B a a a b (sum_eq_refl M B a) E) (sum_order_refl M B a)).
  - exact (sum_successor_le M B a b H).
Qed.

Lemma sum_adjacent_half_bound M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x :
  er_addition M a b x -> (er_equality M a b \/ er_successor M a b) ->
  er_addition M c d x -> er_order M b c \/ er_order M b d.
Proof.
  intros Hab Hstep Hcd. destruct Hstep as [Eab|Habstep].
  - pose proof (sum_add_right M B a b a x (sum_eq_sym M B a b Eab) Hab) as Haa.
    destruct (sum_half_bound M B A a c d x Haa Hcd) as [Hac|Had].
    + left. exact (proj1 (sum_order_proper M B a b c c Eab (sum_eq_refl M B c)) Hac).
    + right. exact (proj1 (sum_order_proper M B a b d d Eab (sum_eq_refl M B d)) Had).
  - destruct (sum_order_total M B b c) as [Hbc|Hcb]; [now left|].
    destruct (proj1 (sum_successor_order M B c a b Habstep) Hcb) as [Hca|Ecb].
    2: { left. exact (proj1 (sum_order_proper M B c b c c Ecb (sum_eq_refl M B c)) (sum_order_refl M B c)). }
    destruct (sum_order_total M B b d) as [Hbd|Hdb]; [now right|].
    destruct (proj1 (sum_successor_order M B d a b Habstep) Hdb) as [Hda|Edb].
    2: { right. exact (proj1 (sum_order_proper M B d b d d Edb (sum_eq_refl M B d)) (sum_order_refl M B d)). }
    destruct (sum_add_decreasing M A a b x a Hab (sum_successor_le M B a b Habstep)) as [r [Hrx Haar]].
    destruct (sum_subpair_exists M B A a a r c d Haar Hca Hda) as [q [Hqr Hcdq]].
    pose proof (sum_add_unique M B c d q x Hcdq Hcd) as Eqx.
    pose proof (proj1 (sum_order_proper M B q x r r Eqx (sum_eq_refl M B r)) Hqr) as Hxr.
    exfalso. apply (sum_successor_strict M B a b Habstep).
    exact (proj2 (sum_add_order M A a b x a r Hab Haar) Hxr).
Qed.

Lemma sum_positive_add_successor_bound M (B : sum_basic_laws M) (A : sum_add_laws M) a b c s :
  er_addition M a b c -> ~ er_zero M a -> er_successor M b s -> er_order M s c.
Proof.
  intros Hsum Ha Hbs. pose proof (proj2 (sum_add_bounds M A a b c Hsum)) as Hbc.
  assert (Hne : ~ er_equality M b c).
  { intro Ebc. destruct (sum_zero_exists M B) as [z Hz].
    pose proof (sum_add_output M B b a c b (sum_eq_sym M B b c Ebc)
      (proj1 (sum_add_commutative M A a b c) Hsum)) as Hbba.
    assert (Hbz : er_addition M b z b) by (apply (proj2 (sum_add_zero M A b z b Hz)), sum_eq_refl, B).
    pose proof (sum_add_cancel M A b a b z Hbba Hbz) as Eaz.
    apply Ha. exact (proj2 (sum_zero_proper M B a z Eaz) Hz). }
  destruct (sum_successor_below M B b c Hbc Hne) as [t [Hbt Htc]].
  pose proof (sum_unary_unique M B 0 b t s Hbt Hbs) as Ets.
  exact (proj1 (sum_order_proper M B t s c c Ets (sum_eq_refl M B c)) Htc).
Qed.

Lemma sum_smaller_part_bound M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x :
  er_addition M a b x -> er_order M a b -> er_addition M c d x ->
  er_order M a c \/ er_order M a d.
Proof.
  intros Hab Hable Hcd.
  destruct (sum_add_decreasing M A a b x a Hab Hable) as [r [Hrx Haar]].
  destruct (sum_subpair_coverage M B A c d x r Hcd Hrx) as [u [v [Huc [Hvd Huv]]]].
  destruct (sum_half_bound M B A a u v r Haar Huv) as [Hau|Hav].
  - left. exact (sum_order_trans M B a u c Hau Huc).
  - right. exact (sum_order_trans M B a v d Hav Hvd).
Qed.

Lemma sum_zero_half_product_bound M (B : sum_basic_laws M) (A : sum_add_laws M)
    (Mul : sum_mul_laws M) u v w t x y z e f q :
  er_zero M u -> er_addition M u v x -> (er_equality M u v \/ er_successor M u v) ->
  er_addition M w t y -> (er_equality M w t \/ er_successor M w t) ->
  er_multiplication M x y z -> er_addition M e f z -> er_multiplication M v t q ->
  er_order M q e \/ er_order M q f.
Proof.
  intros Hu Huv Hadj Hwt Hwtadj Hxy Hef Hvt. destruct Hadj as [Euv|Huvstep].
  - pose proof (proj1 (sum_zero_proper M B u v Euv) Hu) as Hv.
    pose proof (proj1 (sum_mul_zero M Mul t v q Hv)
      (proj1 (sum_mul_commutative M Mul v t q) Hvt)) as Hq.
    left. exact (sum_zero_le M B q e Hq).
  - assert (Hvone : sum_one_value M v) by (exists u; auto).
    pose proof (sum_add_left_zero M A u v x Hu Huv) as Exv.
    pose proof (sum_mul_left_one M B A Mul v y z Hvone (sum_mul_left M B x v y z Exv Hxy)) as Ezy.
    pose proof (sum_mul_left_one M B A Mul v t q Hvone Hvt) as Eqt.
    pose proof (sum_add_output M B e f z y Ezy Hef) as Hefy.
    destruct (sum_adjacent_half_bound M B A w t e f y Hwt Hwtadj Hefy) as [Hte|Htf].
    + left. exact (proj2 (sum_order_proper M B q t e e Eqt (sum_eq_refl M B e)) Hte).
    + right. exact (proj2 (sum_order_proper M B q t f f Eqt (sum_eq_refl M B f)) Htf).
Qed.

Lemma sum_mul_left_successor_value M (B : sum_basic_laws M) (Mul : sum_mul_laws M) a sa b p q :
  er_successor M a sa -> er_multiplication M a b p -> er_multiplication M sa b q -> er_addition M p b q.
Proof.
  intros Hstep Hp Hq. destruct (proj1 (sum_mul_successor M Mul b a sa q Hstep)
    (proj1 (sum_mul_commutative M Mul sa b q) Hq)) as [r [Hr Hrb]].
  pose proof (sum_mul_unique M B b a r p Hr (proj1 (sum_mul_commutative M Mul a b p) Hp)) as Erp.
  exact (sum_add_left M B r p b q Erp Hrb).
Qed.

Theorem sum_half_product_bound M (B : sum_basic_laws M) (A : sum_add_laws M)
    (Mul : sum_mul_laws M) (classic : forall P : Prop, ~ ~ P -> P)
    u v w t x y z e f q :
  er_addition M u v x -> (er_equality M u v \/ er_successor M u v) ->
  er_addition M w t y -> (er_equality M w t \/ er_successor M w t) ->
  er_multiplication M x y z -> er_addition M e f z -> er_multiplication M v t q ->
  er_order M q e \/ er_order M q f.
Proof.
  intros Huv Hadj Hwt Hwtadj Hxy Hef Hvt.
  assert (Hucases : er_zero M u \/ ~ er_zero M u) by (apply classic; tauto).
  destruct Hucases as [Hu|Hu].
  - exact (sum_zero_half_product_bound M B A Mul u v w t x y z e f q Hu Huv Hadj Hwt Hwtadj Hxy Hef Hvt).
  - assert (Hwcases : er_zero M w \/ ~ er_zero M w) by (apply classic; tauto).
    destruct Hwcases as [Hw|Hw].
    + exact (sum_zero_half_product_bound M B A Mul w t u v y x z e f q Hw Hwt Hwtadj Huv Hadj
        (proj1 (sum_mul_commutative M Mul x y z) Hxy) Hef
        (proj1 (sum_mul_commutative M Mul v t q) Hvt)).
    + destruct (proj1 (sum_mul_distributive M Mul y u v x z Huv)
        (proj1 (sum_mul_commutative M Mul x y z) Hxy)) as [l [r [Hyl [Hyr Hlr]]]].
      destruct (proj1 (sum_mul_distributive M Mul u w t y l Hwt)
        (proj1 (sum_mul_commutative M Mul y u l) Hyl)) as [p [s [Huw [Hut Hps]]]].
      destruct (proj1 (sum_mul_distributive M Mul v w t y r Hwt)
        (proj1 (sum_mul_commutative M Mul y v r) Hyr)) as [t0 [q0 [Hvw [Hvq0 Htq0]]]].
      pose proof (sum_mul_unique M B v t q0 q Hvq0 Hvt) as Eq0q.
      pose proof (sum_add_right M B t0 q0 q r Eq0q Htq0) as Htq.
      destruct (proj2 (sum_add_associative M A l t0 q z) (ex_intro _ r (conj Htq Hlr))) as [rest [Hrest Hrestq]].
      destruct (proj1 (sum_add_associative M A p s t0 rest) (ex_intro _ l (conj Hps Hrest))) as [cross [Hcross Hpcross]].
      assert (Hqcross : er_order M q cross).
      { destruct Hadj as [Euv|Huvstep].
        - pose proof (sum_mul_unique M B v t s q (sum_mul_left M B u v t s Euv Hut) Hvt) as Esq.
          exact (proj1 (sum_order_proper M B s q cross cross Esq (sum_eq_refl M B cross))
            (proj1 (sum_add_bounds M A s t0 cross Hcross))).
        - destruct Hwtadj as [Ewt|Hwtstep].
          + pose proof (proj1 (sum_binary_proper M B 1 v v w t t0 t0 (sum_eq_refl M B v) Ewt
              (sum_eq_refl M B t0)) Hvw) as Hvt0.
            pose proof (sum_mul_unique M B v t t0 q Hvt0 Hvt) as Etq.
            exact (proj1 (sum_order_proper M B t0 q cross cross Etq (sum_eq_refl M B cross))
              (proj2 (sum_add_bounds M A s t0 cross Hcross))).
          + pose proof (sum_mul_left_successor_value M B Mul u v t s q Huvstep Hut Hvt) as Hstq.
            pose proof (sum_mul_left_successor_value M B Mul u v w p t0 Huvstep Huw Hvw) as Hpwt.
            assert (Hpnonzero : ~ er_zero M p).
            { intro Hpzero. apply Hu. exact (sum_le_zero M B u p Hpzero (sum_mul_bound M Mul u w p Huw Hw)). }
            pose proof (sum_positive_add_successor_bound M B A p w t0 t Hpwt Hpnonzero Hwtstep) as Htt0.
            exact (proj1 (sum_add_order M A s t q t0 cross Hstq Hcross) Htt0). }
      pose proof (sum_order_trans M B q cross rest Hqcross (proj2 (sum_add_bounds M A p cross rest Hpcross))) as Hqrest.
      exact (sum_smaller_part_bound M B A q rest e f z
        (proj1 (sum_add_commutative M A rest q z) Hrestq) Hqrest Hef).
Qed.

Print Assumptions sum_adjacent_half_bound.
Print Assumptions sum_zero_half_product_bound.
Print Assumptions sum_half_product_bound.
