(** Arithmetic adequacy of the bounded SUM witnesses in a common partial
    ordered arithmetic. All operations are graphs; no missing sum or product
    is silently supplied by a total function. *)
From Stdlib Require Import Lists.List.
From Hw Require Import EARelationalSemantics SumArithmeticLaws.
Unset Implicit Arguments.

Definition sum_downward M (D : er_carrier M -> Prop) :=
  forall a b, D b -> er_order M a b -> D a.

Definition sum_pair_equality M D a b c d :=
  (exists z, D z /\ er_order M z c /\ er_addition M a z c /\ er_addition M d z b) \/
  (exists z, D z /\ er_order M z d /\ er_addition M b z d /\ er_addition M c z a).

Definition sum_pair_order M D a b c d :=
  exists u, D u /\ er_order M u c /\
  exists v, D v /\ er_order M v d /\ sum_pair_equality M D a b u v.

Definition sum_pair_successor_branch M D a b c d :=
  exists u, D u /\ er_order M u c /\
  exists v, D v /\ er_order M v c /\
    er_successor M u v /\ er_addition M a v c /\ er_addition M d u b.
Definition sum_pair_successor M D a b c d :=
  sum_pair_successor_branch M D a b c d \/ sum_pair_successor_branch M D b a d c.

Definition sum_pair_one M D a :=
  exists z, D z /\ er_order M z a /\ er_zero M z /\ er_successor M z a.
Definition sum_pair_exp_branch M D a b c d bound :=
  exists z, D z /\ er_order M z bound /\ er_addition M a b z /\
  exists p, D p /\ er_order M p z /\ er_successor M p z /\
  exists w, D w /\ er_order M w bound /\ er_exponent M p w /\ sum_pair_equality M D w w c d.
Definition sum_pair_exponent M D a b c d :=
  ((er_zero M a /\ er_zero M b) /\
    ((er_zero M c /\ sum_pair_one M D d) \/ (sum_pair_one M D c /\ er_zero M d))) \/
  (~ (er_zero M a /\ er_zero M b) /\
    ((er_order M d c /\ sum_pair_exp_branch M D a b c d c) \/
     (er_order M c d /\ sum_pair_exp_branch M D a b c d d))).

Lemma sum_add_output M (B : sum_basic_laws M) a b c d :
  er_equality M c d -> er_addition M a b c -> er_addition M a b d.
Proof.
  intros E H. apply (proj1 (sum_binary_proper M B 0 a a b b c d
    (sum_eq_refl M B a) (sum_eq_refl M B b) E)). exact H.
Qed.
Lemma sum_add_left M (B : sum_basic_laws M) a e b c :
  er_equality M a e -> er_addition M a b c -> er_addition M e b c.
Proof.
  intros E H. apply (proj1 (sum_binary_proper M B 0 a e b b c c
    E (sum_eq_refl M B b) (sum_eq_refl M B c))). exact H.
Qed.
Lemma sum_add_right M (B : sum_basic_laws M) a b e c :
  er_equality M b e -> er_addition M a b c -> er_addition M a e c.
Proof.
  intros E H. apply (proj1 (sum_binary_proper M B 0 a a b e c c
    (sum_eq_refl M B a) E (sum_eq_refl M B c))). exact H.
Qed.
Lemma sum_add_unique M (B : sum_basic_laws M) a b c d :
  er_addition M a b c -> er_addition M a b d -> er_equality M c d.
Proof. apply (sum_binary_unique M B 0). Qed.

Lemma sum_succ_input M (B : sum_basic_laws M) a e b :
  er_equality M a e -> er_successor M a b -> er_successor M e b.
Proof.
  intros E H. apply (proj1 (sum_unary_proper M B 0 a e b b E (sum_eq_refl M B b))). exact H.
Qed.
Lemma sum_succ_output M (B : sum_basic_laws M) a b e :
  er_equality M b e -> er_successor M a b -> er_successor M a e.
Proof.
  intros E H. apply (proj1 (sum_unary_proper M B 0 a a b e (sum_eq_refl M B a) E)). exact H.
Qed.

Lemma sum_equal_difference M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x z :
  er_addition M a b x -> er_addition M c d x -> er_addition M a z c -> er_addition M d z b.
Proof.
  intros Hab Hcd Haz.
  destruct (proj1 (sum_add_associative M A a z d x) (ex_intro _ c (conj Haz Hcd)))
    as [r [Hzd Har]].
  pose proof (sum_add_cancel M A a b x r Hab Har) as Ebr.
  apply (proj1 (sum_add_commutative M A z d b)).
  exact (sum_add_output M B z d r b (sum_eq_sym M B b r Ebr) Hzd).
Qed.

Lemma sum_difference_equal M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d x y z :
  er_addition M a b x -> er_addition M c d y ->
  er_addition M a z c -> er_addition M d z b -> er_equality M x y.
Proof.
  intros Hab Hcd Haz Hdz.
  destruct (proj1 (sum_add_associative M A a z d y) (ex_intro _ c (conj Haz Hcd)))
    as [r [Hzd Har]].
  pose proof (sum_add_unique M B z d r b Hzd (proj1 (sum_add_commutative M A d z b) Hdz)) as Erb.
  exact (sum_add_unique M B a b x y Hab (sum_add_right M B a r b y Erb Har)).
Qed.

Theorem sum_equality_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    D (HD : sum_downward M D) a b c d x y : D c -> D d ->
  er_addition M a b x -> er_addition M c d y ->
  (er_equality M x y <-> sum_pair_equality M D a b c d).
Proof.
  intros Hc Hd Hab Hcd. split.
  - intro Exy. pose proof (sum_add_output M B a b x y Exy Hab) as Haby.
    destruct (sum_order_total M B a c) as [Hac|Hca].
    + destruct (sum_add_interval M A a c Hac) as [z Haz]. left. exists z.
      pose proof (proj2 (sum_add_bounds M A a z c Haz)) as Hzc.
      repeat split; try assumption; [exact (HD z c Hc Hzc)|].
      exact (sum_equal_difference M B A a b c d y z Haby Hcd Haz).
    + destruct (sum_add_interval M A c a Hca) as [z Hcz].
      pose proof (sum_equal_difference M B A c d a b y z Hcd Haby Hcz) as Hbz.
      pose proof (proj2 (sum_add_bounds M A b z d Hbz)) as Hzd.
      right. exists z. repeat split; try assumption. exact (HD z d Hd Hzd).
  - intros [[z [_ [_ [Haz Hdz]]]]|[z [_ [_ [Hbz Hcz]]]]].
    + exact (sum_difference_equal M B A a b c d x y z Hab Hcd Haz Hdz).
    + exact (sum_difference_equal M B A b a d c x y z
        (proj1 (sum_add_commutative M A a b x) Hab)
        (proj1 (sum_add_commutative M A c d y) Hcd) Hbz Hcz).
Qed.

Lemma sum_subpair_exists M (B : sum_basic_laws M) (A : sum_add_laws M) a b x u v :
  er_addition M a b x -> er_order M u a -> er_order M v b ->
  exists w, er_order M w x /\ er_addition M u v w.
Proof.
  intros Hab Hua Hvb.
  destruct (sum_add_decreasing M A b a x u (proj1 (sum_add_commutative M A a b x) Hab) Hua)
    as [q [Hqx Hbu]].
  destruct (sum_add_decreasing M A u b q v (proj1 (sum_add_commutative M A b u q) Hbu) Hvb)
    as [w [Hwq Huv]].
  exists w. split; [exact (sum_order_trans M B w q x Hwq Hqx)|exact Huv].
Qed.

Lemma sum_subpair_coverage M (B : sum_basic_laws M) (A : sum_add_laws M) a b x w :
  er_addition M a b x -> er_order M w x ->
  exists u v, er_order M u a /\ er_order M v b /\ er_addition M u v w.
Proof.
  intros Hab Hwx. destruct (sum_order_total M B w a) as [Hwa|Haw].
  - destruct (sum_zero_exists M B) as [z Hz]. exists w, z. repeat split.
    + exact Hwa.
    + exact (sum_zero_le M B z b Hz).
    + apply (proj2 (sum_add_zero M A w z w Hz)), sum_eq_refl, B.
  - destruct (sum_add_interval M A a w Haw) as [v Hav]. exists a, v. repeat split.
    + apply sum_order_refl, B.
    + exact (proj2 (sum_add_order M A a v w b x Hav Hab) Hwx).
    + exact Hav.
Qed.

Theorem sum_order_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    D (HD : sum_downward M D) a b c d x y : D c -> D d ->
  er_addition M a b x -> er_addition M c d y ->
  (er_order M x y <-> sum_pair_order M D a b c d).
Proof.
  intros Hc Hd Hab Hcd. split.
  - intro Hxy. destruct (sum_subpair_coverage M B A c d y x Hcd Hxy)
      as [u [v [Huc [Hvd Huv]]]].
    assert (Hu : D u) by exact (HD u c Hc Huc).
    assert (Hv : D v) by exact (HD v d Hd Hvd).
    exists u. repeat split; try assumption. exists v. repeat split; try assumption.
    apply (proj1 (sum_equality_adequate M B A D HD a b u v x x Hu Hv Hab Huv)).
    apply sum_eq_refl, B.
  - intros [u [Hu [Huc [v [Hv [Hvd Heq]]]]]].
    destruct (sum_subpair_exists M B A c d y u v Hcd Huc Hvd) as [w [Hwy Huv]].
    pose proof (proj2 (sum_equality_adequate M B A D HD a b u v x w Hu Hv Hab Huv) Heq) as Exw.
    exact (proj2 (sum_order_proper M B x w y y Exw (sum_eq_refl M B y)) Hwy).
Qed.

Lemma sum_add_associative_values M (B : sum_basic_laws M) (A : sum_add_laws M) a b c x y z :
  er_addition M a b x -> er_addition M b c y ->
  (er_addition M x c z <-> er_addition M a y z).
Proof.
  intros Hab Hbc. split.
  - intro Hxc. destruct (proj1 (sum_add_associative M A a b c z) (ex_intro _ x (conj Hab Hxc)))
      as [t [Hbt Hat]].
    exact (sum_add_right M B a t y z (sum_add_unique M B b c t y Hbt Hbc) Hat).
  - intro Hay. destruct (proj2 (sum_add_associative M A a b c z) (ex_intro _ y (conj Hbc Hay)))
      as [t [Habt Htc]].
    exact (sum_add_left M B t x c z (sum_add_unique M B a b t x Habt Hab) Htc).
Qed.

Lemma sum_successor_injective M (B : sum_basic_laws M) a b c :
  er_successor M a c -> er_successor M b c -> er_equality M a b.
Proof.
  intros Hac Hbc. apply (sum_order_antisym M B).
  - destruct (proj1 (sum_successor_order M B a b c Hbc) (sum_successor_le M B a c Hac)) as [H|E]; [exact H|].
    exfalso. apply (sum_successor_strict M B a c Hac).
    exact (proj1 (sum_order_proper M B a c a a E (sum_eq_refl M B a)) (sum_order_refl M B a)).
  - destruct (proj1 (sum_successor_order M B b a c Hac) (sum_successor_le M B b c Hbc)) as [H|E]; [exact H|].
    exfalso. apply (sum_successor_strict M B b c Hbc).
    exact (proj1 (sum_order_proper M B b c b b E (sum_eq_refl M B b)) (sum_order_refl M B b)).
Qed.

Lemma sum_successor_first_branch M (B : sum_basic_laws M) (A : sum_add_laws M)
    D (HD : sum_downward M D) a b c d x y : D c ->
  er_addition M a b x -> er_addition M c d y -> er_successor M x y ->
  er_order M a c -> ~ er_equality M a c -> sum_pair_successor_branch M D a b c d.
Proof.
  intros Hc Hab Hcd Hxy Hac Hne.
  destruct (sum_add_interval M A a c Hac) as [v Hav].
  assert (Hvnonzero : ~ er_zero M v).
  { intro Hv. apply Hne, (sum_eq_sym M B).
    exact (proj1 (sum_add_zero M A a v c Hv) Hav). }
  destruct (sum_predecessor M B v Hvnonzero) as [u Huv].
  destruct (proj1 (sum_add_successor M A a u v c Huv) Hav) as [p [Hau Hpc]].
  destruct (proj1 (sum_add_successor M A d p c y Hpc)
    (proj1 (sum_add_commutative M A c d y) Hcd)) as [t [Hdp Hty]].
  pose proof (sum_successor_injective M B t x y Hty Hxy) as Etx.
  pose proof (sum_add_output M B d p t x Etx Hdp) as Hdpx.
  destruct (proj1 (sum_add_associative M A a u d x)
    (ex_intro _ p (conj Hau (proj1 (sum_add_commutative M A d p x) Hdpx))))
    as [q [Hud Haq]].
  pose proof (sum_add_cancel M A a q x b Haq Hab) as Eqb.
  pose proof (proj2 (sum_add_bounds M A a v c Hav)) as Hvc.
  pose proof (sum_order_trans M B u v c (sum_successor_le M B u v Huv) Hvc) as Huc.
  exists u. repeat split; try assumption; [exact (HD u c Hc Huc)|].
  exists v. repeat split; try assumption; [exact (HD v c Hc Hvc)|].
  apply (proj1 (sum_add_commutative M A u d b)). exact (sum_add_output M B u d q b Eqb Hud).
Qed.

Lemma sum_successor_branch_sound M (B : sum_basic_laws M) (A : sum_add_laws M)
    D a b c d x y : er_addition M a b x -> er_addition M c d y ->
  sum_pair_successor_branch M D a b c d -> er_successor M x y.
Proof.
  intros Hab Hcd [u [_ [_ [v [_ [_ [Huv [Hav Hdu]]]]]]]].
  destruct (proj1 (sum_add_successor M A a u v c Huv) Hav) as [p [Hau Hpc]].
  pose proof (proj1 (sum_add_commutative M A d u b) Hdu) as Hud.
  pose proof (proj2 (sum_add_associative_values M B A a u d p b x Hau Hud) Hab) as Hpd.
  destruct (proj1 (sum_add_successor M A d p c y Hpc)
    (proj1 (sum_add_commutative M A c d y) Hcd)) as [r [Hdr Hry]].
  pose proof (sum_add_unique M B d p r x Hdr (proj1 (sum_add_commutative M A p d x) Hpd)) as Erx.
  exact (sum_succ_input M B r x y Erx Hry).
Qed.

Theorem sum_successor_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    (classic : forall P : Prop, ~ ~ P -> P) D (HD : sum_downward M D) a b c d x y :
  D c -> D d -> er_addition M a b x -> er_addition M c d y ->
  (er_successor M x y <-> sum_pair_successor M D a b c d).
Proof.
  intros Hc Hd Hab Hcd. split.
  - intro Hxy.
    assert (Hstrict : (er_order M a c /\ ~ er_equality M a c) \/
      (er_order M b d /\ ~ er_equality M b d)).
    { destruct (sum_order_total M B a c) as [Hac|Hca].
      - assert (Heq : er_equality M a c \/ ~ er_equality M a c) by (apply classic; tauto).
        destruct Heq as [Eac|Hne]; [|left; auto].
        right. assert (Hacy : er_addition M a d y) by
          exact (sum_add_left M B c a d y (sum_eq_sym M B a c Eac) Hcd).
        split.
        + exact (proj2 (sum_add_order M A a b x d y Hab Hacy) (sum_successor_le M B x y Hxy)).
        + intro Ebd. pose proof (sum_add_unique M B a b x y Hab
            (sum_add_right M B a d b y (sum_eq_sym M B b d Ebd) Hacy)) as Exy.
          apply (sum_successor_strict M B x y Hxy).
          exact (proj1 (sum_order_proper M B x y x x Exy (sum_eq_refl M B x)) (sum_order_refl M B x)).
      - assert (Hnot : ~ er_order M d b).
        { intro Hdb. destruct (sum_subpair_exists M B A a b x c d Hab Hca Hdb) as [w [Hwx Hcdw]].
          pose proof (sum_add_unique M B c d w y Hcdw Hcd) as Ewy.
          apply (sum_successor_strict M B x y Hxy).
          exact (proj1 (sum_order_proper M B w y x x Ewy (sum_eq_refl M B x)) Hwx). }
        right. destruct (sum_order_total M B b d) as [Hbd|Hdb]; [|contradiction]. split; [exact Hbd|].
        intro Ebd. apply Hnot.
        exact (proj1 (sum_order_proper M B b d b b Ebd (sum_eq_refl M B b)) (sum_order_refl M B b)). }
    destruct Hstrict as [[Hac Hne]|[Hbd Hne]].
    + left. exact (sum_successor_first_branch M B A D HD a b c d x y Hc Hab Hcd Hxy Hac Hne).
    + right. exact (sum_successor_first_branch M B A D HD b a d c x y Hd
        (proj1 (sum_add_commutative M A a b x) Hab)
        (proj1 (sum_add_commutative M A c d y) Hcd) Hxy Hbd Hne).
  - intros [H|H].
    + exact (sum_successor_branch_sound M B A D a b c d x y Hab Hcd H).
    + exact (sum_successor_branch_sound M B A D b a d c x y
        (proj1 (sum_add_commutative M A a b x) Hab)
        (proj1 (sum_add_commutative M A c d y) Hcd) H).
Qed.

Lemma sum_difference_value M (B : sum_basic_laws M) (A : sum_add_laws M) a b c d y z :
  er_addition M c d y -> er_addition M a z c -> er_addition M d z b -> er_addition M a b y.
Proof.
  intros Hcd Haz Hdz.
  destruct (proj1 (sum_add_associative M A a z d y) (ex_intro _ c (conj Haz Hcd)))
    as [r [Hzd Har]].
  pose proof (sum_add_unique M B z d r b Hzd (proj1 (sum_add_commutative M A d z b) Hdz)) as Erb.
  exact (sum_add_right M B a r b y Erb Har).
Qed.

Theorem sum_equality_value M (B : sum_basic_laws M) (A : sum_add_laws M) D a b c d y :
  er_addition M c d y -> sum_pair_equality M D a b c d -> er_addition M a b y.
Proof.
  intros Hcd [[z [_ [_ [Haz Hdz]]]]|[z [_ [_ [Hbz Hcz]]]]].
  - exact (sum_difference_value M B A a b c d y z Hcd Haz Hdz).
  - apply (proj1 (sum_add_commutative M A b a y)).
    exact (sum_difference_value M B A b a d c y z
      (proj1 (sum_add_commutative M A c d y) Hcd) Hbz Hcz).
Qed.

Theorem sum_zero_adequate M (B : sum_basic_laws M) (A : sum_add_laws M) a b x :
  er_addition M a b x -> (er_zero M x <-> er_zero M a /\ er_zero M b).
Proof.
  intro H. split.
  - intro Hx. destruct (sum_add_bounds M A a b x H) as [Ha Hb].
    split; [exact (sum_le_zero M B a x Hx Ha)|exact (sum_le_zero M B b x Hx Hb)].
  - intros [Ha Hb]. pose proof (proj1 (sum_add_zero M A a b x Hb) H) as Exa.
    exact (proj2 (sum_zero_proper M B x a Exa) Ha).
Qed.

Definition sum_one_value M a := exists z, er_zero M z /\ er_successor M z a.

Lemma sum_one_proper M (B : sum_basic_laws M) a b :
  er_equality M a b -> sum_one_value M a -> sum_one_value M b.
Proof. intros E [z [Hz Hza]]. exists z. split; [exact Hz|exact (sum_succ_output M B z a b E Hza)]. Qed.

Lemma sum_one_witness M (B : sum_basic_laws M) D (HD : sum_downward M D) a :
  D a -> (sum_one_value M a <-> sum_pair_one M D a).
Proof.
  intro Ha. split.
  - intros [z [Hz Hza]]. exists z. pose proof (sum_successor_le M B z a Hza) as Hle.
    repeat split; try assumption. exact (HD z a Ha Hle).
  - intros [z [_ [_ [Hz Hza]]]]. exists z. auto.
Qed.

Lemma sum_one_split M (B : sum_basic_laws M) (A : sum_add_laws M) c d y :
  er_addition M c d y ->
  (sum_one_value M y <->
    (er_zero M c /\ sum_one_value M d) \/ (sum_one_value M c /\ er_zero M d)).
Proof.
  intro Hcd. split.
  - intros [z [Hz Hzy]].
    destruct (proj1 (sum_successor_order M B c z y Hzy) (proj1 (sum_add_bounds M A c d y Hcd))) as [Hcz|Ecy].
    + pose proof (sum_le_zero M B c z Hz Hcz) as Hc. left. split; [exact Hc|].
      pose proof (proj1 (sum_add_zero M A d c y Hc) (proj1 (sum_add_commutative M A c d y) Hcd)) as Eyd.
      exists z. split; [exact Hz|exact (sum_succ_output M B z y d Eyd Hzy)].
    + assert (Hcz : er_addition M c z y).
      { apply (proj2 (sum_add_zero M A c z y Hz)), sum_eq_sym; assumption. }
      pose proof (sum_add_cancel M A c d y z Hcd Hcz) as Edz.
      right. split.
      * exists z. split; [exact Hz|exact (sum_succ_output M B z y c (sum_eq_sym M B c y Ecy) Hzy)].
      * exact (proj2 (sum_zero_proper M B d z Edz) Hz).
  - intros [[Hc Hd]|[Hc Hd]].
    + pose proof (proj1 (sum_add_zero M A d c y Hc) (proj1 (sum_add_commutative M A c d y) Hcd)) as Eyd.
      exact (sum_one_proper M B d y (sum_eq_sym M B y d Eyd) Hd).
    + pose proof (proj1 (sum_add_zero M A c d y Hd) Hcd) as Eyc.
      exact (sum_one_proper M B c y (sum_eq_sym M B y c Eyc) Hc).
Qed.

Lemma sum_half_bound M (B : sum_basic_laws M) (A : sum_add_laws M) r c d y :
  er_addition M r r y -> er_addition M c d y -> er_order M r c \/ er_order M r d.
Proof.
  intros Hrr Hcd. destruct (sum_order_total M B r c) as [Hrc|Hcr]; [now left|].
  destruct (sum_order_total M B r d) as [Hrd|Hdr]; [now right|].
  destruct (sum_add_decreasing M A r r y c Hrr Hcr) as [q [Hqy Hrc]].
  pose proof (proj1 (sum_add_commutative M A r c q) Hrc) as Hcrq.
  pose proof (proj1 (sum_add_order M A c d y r q Hcd Hcrq) Hdr) as Hyq.
  pose proof (sum_order_antisym M B q y Hqy Hyq) as Eqy.
  pose proof (sum_add_output M B r c q y Eqy Hrc) as Hrcy.
  pose proof (sum_add_cancel M A r r y c Hrr Hrcy) as Erc.
  left. exact (proj1 (sum_order_proper M B r r r c (sum_eq_refl M B r) Erc) (sum_order_refl M B r)).
Qed.

Lemma sum_exp_branch_value M (B : sum_basic_laws M) (A : sum_add_laws M) (E : sum_exp_laws M)
    D a b c d x y bound : er_addition M a b x -> er_addition M c d y ->
  sum_pair_exp_branch M D a b c d bound -> er_exponent M x y.
Proof.
  intros Hab Hcd [z [_ [_ [Habz [p [_ [_ [Hpz [w [_ [_ [Hpw Heq]]]]]]]]]]]].
  pose proof (sum_equality_value M B A D w w c d y Hcd Heq) as Hww.
  pose proof (proj2 (sum_exp_successor M E p z y Hpz) (ex_intro _ w (conj Hpw Hww))) as Hzy.
  pose proof (sum_add_unique M B a b z x Habz Hab) as Ezx.
  exact (proj1 (sum_unary_proper M B 1 z x y y Ezx (sum_eq_refl M B y)) Hzy).
Qed.

Lemma sum_exp_branch_witness M (B : sum_basic_laws M) (A : sum_add_laws M) (E : sum_exp_laws M)
    D (HD : sum_downward M D) a b c d x y p r bound :
  D c -> D d -> D bound -> er_addition M a b x -> er_addition M c d y ->
  er_successor M p x -> er_exponent M p r -> er_addition M r r y -> er_order M r bound ->
  sum_pair_exp_branch M D a b c d bound.
Proof.
  intros Hc Hd Hbound Hab Hcd Hpx Hpr Hrr Hrb.
  pose proof (sum_exp_index_successor M E p x r Hpx Hpr) as Hxr.
  pose proof (sum_order_trans M B x r bound Hxr Hrb) as Hxb.
  pose proof (sum_successor_le M B p x Hpx) as Hpxle.
  assert (Hx : D x) by exact (HD x bound Hbound Hxb).
  assert (Hp : D p) by exact (HD p x Hx Hpxle).
  assert (Hr : D r) by exact (HD r bound Hbound Hrb).
  exists x. repeat split; try assumption. exists p. repeat split; try assumption.
  exists r. repeat split; try assumption.
  apply (proj1 (sum_equality_adequate M B A D HD r r c d y y Hc Hd Hrr Hcd)).
  apply sum_eq_refl, B.
Qed.

Theorem sum_exponent_adequate M (B : sum_basic_laws M) (A : sum_add_laws M)
    (E : sum_exp_laws M) (classic : forall P : Prop, ~ ~ P -> P)
    D (HD : sum_downward M D) a b c d x y :
  D c -> D d -> er_addition M a b x -> er_addition M c d y ->
  (er_exponent M x y <-> sum_pair_exponent M D a b c d).
Proof.
  intros Hc Hd Hab Hcd. split.
  - intro Hexp. assert (Hcases : er_zero M x \/ ~ er_zero M x) by (apply classic; tauto).
    destruct Hcases as [Hx|Hx].
    + left. split; [exact (proj1 (sum_zero_adequate M B A a b x Hab) Hx)|].
      pose proof (proj1 (sum_exp_zero M E x y Hx) Hexp) as Hone.
      destruct (proj1 (sum_one_split M B A c d y Hcd) Hone) as [[Hz Ho]|[Ho Hz]].
      * left. split; [exact Hz|exact (proj1 (sum_one_witness M B D HD d Hd) Ho)].
      * right. split; [exact (proj1 (sum_one_witness M B D HD c Hc) Ho)|exact Hz].
    + right. split; [intro H; apply Hx; exact (proj2 (sum_zero_adequate M B A a b x Hab) H)|].
      destruct (sum_predecessor M B x Hx) as [p Hpx].
      destruct (proj1 (sum_exp_successor M E p x y Hpx) Hexp) as [r [Hpr Hrr]].
      pose proof (sum_half_bound M B A r c d y Hrr Hcd) as Hhalf.
      destruct (sum_order_total M B d c) as [Hdc|Hcdle].
      * left. split; [exact Hdc|].
        apply (sum_exp_branch_witness M B A E D HD a b c d x y p r c Hc Hd Hc Hab Hcd Hpx Hpr Hrr).
        destruct Hhalf as [Hrc|Hrd]; [exact Hrc|exact (sum_order_trans M B r d c Hrd Hdc)].
      * right. split; [exact Hcdle|].
        apply (sum_exp_branch_witness M B A E D HD a b c d x y p r d Hc Hd Hd Hab Hcd Hpx Hpr Hrr).
        destruct Hhalf as [Hrc|Hrd]; [exact (sum_order_trans M B r c d Hrc Hcdle)|exact Hrd].
  - intros [[Hz Hones]|[_ [[_ Hbranch]|[_ Hbranch]]]].
    + pose proof (proj2 (sum_zero_adequate M B A a b x Hab) Hz) as Hx.
      apply (proj2 (sum_exp_zero M E x y Hx)). apply (proj2 (sum_one_split M B A c d y Hcd)).
      destruct Hones as [[Hcz Hdo]|[Hco Hdz]].
      * left. split; [exact Hcz|exact (proj2 (sum_one_witness M B D HD d Hd) Hdo)].
      * right. split; [exact (proj2 (sum_one_witness M B D HD c Hc) Hco)|exact Hdz].
    + exact (sum_exp_branch_value M B A E D a b c d x y c Hab Hcd Hbranch).
    + exact (sum_exp_branch_value M B A E D a b c d x y d Hab Hcd Hbranch).
Qed.

Print Assumptions sum_equality_adequate.
Print Assumptions sum_subpair_exists.
Print Assumptions sum_subpair_coverage.
Print Assumptions sum_order_adequate.
Print Assumptions sum_successor_adequate.
Print Assumptions sum_equality_value.
Print Assumptions sum_zero_adequate.
Print Assumptions sum_half_bound.
Print Assumptions sum_exponent_adequate.
