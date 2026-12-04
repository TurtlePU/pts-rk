(** Concrete relational cardinal operations. Every representative remains a
    core set; equality of cardinals is the already proved equinumerosity
    relation. Addition uses two explicit tag parameters. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List.
From Hw Require Import Syntax Hilbert Theories RelationalInterpretation HInterpretation
  HOrdinalGraphs HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore
  HSetoidFiniteRank HSetoidCoreModel HSetoidCardinalSets HSetoidCardinalRelations
  HSetoidCardinalEquivalence HSetoidFiniteSets HSetoidFinitePowerset HSetoidDefinableGraphs
  HSetoidDenoteTactics.
Import ListNotations.
Unset Implicit Arguments.

Definition hcs_product_template :=
  All (Iff (mem (Var 0) (Var 3)) hcs_product_member_template).
Definition hcs_product_formula a b p := h_instance hcs_product_template [a; b; p].
Theorem hcs_product_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_product_template <-> hcs_product M (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_product_template, hcs_product. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite (hcs_product_member_denote M classic).
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.
Theorem hcs_product_formula_denote M (classic : h_classical) rho a b p :
  hs_formula_denote M rho (hcs_product_formula a b p) <->
  hcs_product M (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho p).
Proof.
  unfold hcs_product_formula. rewrite hss_instance_denote, (hcs_product_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.
Theorem hcs_product_unique M (classic : h_classical) : hs_model M -> forall a b p q,
  hcs_product M a b p -> hcs_product M a b q -> hs_equality M p q.
Proof.
  intros HM a b p q Hp Hq. apply (proj2 (hs_model_extensionality M classic HM p q)).
  intro z. specialize (Hp z). specialize (Hq z). tauto.
Qed.

Definition hcs_coproduct M tag0 tag1 a b c := forall t, hs_membership M t c <->
  (exists x, hs_membership M x a /\ hcs_opair M x tag0 t) \/
  (exists y, hs_membership M y b /\ hcs_opair M y tag1 t).
Definition hcs_coproduct_member_template :=
  Or (Ex (And (mem (Var 0) (Var 2)) (h_opair_formula (Var 0) (Var 4) (Var 1))))
     (Ex (And (mem (Var 0) (Var 3)) (h_opair_formula (Var 0) (Var 5) (Var 1)))).
Definition hcs_coproduct_template :=
  All (Iff (mem (Var 0) (Var 3))
    (h_instance hcs_coproduct_member_template [Var 0; Var 1; Var 2; Var 4; Var 5])).
Definition hcs_coproduct_formula a b c tag0 tag1 :=
  h_instance hcs_coproduct_template [a; b; c; tag0; tag1].

Theorem hcs_coproduct_member_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_coproduct_member_template <->
  (exists x, hs_membership M x (rho 1) /\ hcs_opair M x (rho 3) (rho 0)) \/
  (exists y, hs_membership M y (rho 2) /\ hcs_opair M y (rho 4) (rho 0)).
Proof.
  unfold hcs_coproduct_member_template. rewrite (hss_denote_or M classic).
  repeat first [progress setoid_rewrite (hcs_opair_formula_denote M classic)
    |progress setoid_rewrite (hss_denote_ex M classic)
    |progress setoid_rewrite (hss_denote_and M classic)].
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend]. reflexivity.
Qed.
Theorem hcs_coproduct_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_coproduct_template <->
  hcs_coproduct M (rho 3) (rho 4) (rho 0) (rho 1) (rho 2).
Proof.
  unfold hcs_coproduct_template, hcs_coproduct. rewrite hss_denote_all.
  setoid_rewrite (hss_denote_iff M classic). setoid_rewrite hss_instance_denote.
  setoid_rewrite (hcs_coproduct_member_denote M classic).
  setoid_rewrite hss_denote_mem. cbn [hs_term_denote hs_extend h_slots]. reflexivity.
Qed.
Theorem hcs_coproduct_formula_denote M (classic : h_classical) rho a b c tag0 tag1 :
  hs_formula_denote M rho (hcs_coproduct_formula a b c tag0 tag1) <->
  hcs_coproduct M (hs_term_denote M rho tag0) (hs_term_denote M rho tag1)
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  unfold hcs_coproduct_formula. rewrite hss_instance_denote, (hcs_coproduct_template_denote M classic).
  cbn [h_slots hs_term_denote]. reflexivity.
Qed.

Theorem hcs_coproduct_core_exists M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a b,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> hss_rank_core M a -> hss_rank_core M b ->
  exists c, hss_rank_core M c /\ hcs_coproduct M tag0 tag1 a b c.
Proof.
  intros HM tag0 tag1 a b Ht0 Ht1 Ha Hb.
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM tag0 tag0 Ht0 Ht0)
    as [s0 [Hs0 Hsingle0]].
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM tag1 tag1 Ht1 Ht1)
    as [s1 [Hs1 Hsingle1]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a s0 Ha Hs0)
    as [p [Hp Hproduct0]].
  destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM b s1 Hb Hs1)
    as [q [Hq Hproduct1]].
  destruct (hcs_union_core_exists M classic rank_laws trichotomy_laws HM p q Hp Hq)
    as [c [Hc Hunion]]. exists c. split; [exact Hc|]. intro z. rewrite (Hunion z). split.
  - intros [Hz|Hz].
    + left. apply Hproduct0 in Hz as [x [Hx [y [Hy Hop]]]]. exists x. split; [exact Hx|].
      destruct (proj1 (Hsingle0 y) Hy) as [Ey|Ey];
        exact (hcs_opair_transport M classic HM x x y tag0 z z
          (hs_model_reflexive M HM x) Ey (hs_model_reflexive M HM z) Hop).
    + right. apply Hproduct1 in Hz as [x [Hx [y [Hy Hop]]]]. exists x. split; [exact Hx|].
      destruct (proj1 (Hsingle1 y) Hy) as [Ey|Ey];
        exact (hcs_opair_transport M classic HM x x y tag1 z z
          (hs_model_reflexive M HM x) Ey (hs_model_reflexive M HM z) Hop).
  - intros [[x [Hx Hop]]|[x [Hx Hop]]].
    + left. apply (proj2 (Hproduct0 z)). exists x. split; [exact Hx|]. exists tag0.
      split; [exact (hcs_pair_left M HM tag0 tag0 s0 Hsingle0)|exact Hop].
    + right. apply (proj2 (Hproduct1 z)). exists x. split; [exact Hx|]. exists tag1.
      split; [exact (hcs_pair_left M HM tag1 tag1 s1 Hsingle1)|exact Hop].
Qed.

Theorem hcs_coproduct_unique M (classic : h_classical) : hs_model M -> forall tag0 tag1 a b c d,
  hcs_coproduct M tag0 tag1 a b c -> hcs_coproduct M tag0 tag1 a b d -> hs_equality M c d.
Proof.
  intros HM tag0 tag1 a b c d Hc Hd. apply (proj2 (hs_model_extensionality M classic HM c d)).
  intro z. specialize (Hc z). specialize (Hd z). tauto.
Qed.

Definition hcs_successor M a b := exists s, hcs_adjoin M a a s /\ hcs_equinumerous M s b.
Definition hcs_order M a b := exists c, hss_subset M c b /\ hcs_equinumerous M a c.
Definition hcs_exponent M a b := exists p, hss_pow M a p /\ hcs_equinumerous M p b.
Definition hcs_multiplication M a b c := exists p, hcs_product M a b p /\ hcs_equinumerous M p c.
Definition hcs_addition M tag0 tag1 a b c :=
  exists s, hcs_coproduct M tag0 tag1 a b s /\ hcs_equinumerous M s c.

Definition hcs_successor_template :=
  Ex (And (hcs_adjoin_formula (Var 1) (Var 1) (Var 0)) (hcs_equinumerous_formula (Var 0) (Var 2))).
Definition hcs_order_template :=
  Ex (And (subset (Var 0) (Var 2)) (hcs_equinumerous_formula (Var 1) (Var 0))).
Definition hcs_exponent_template :=
  Ex (And (h_pow_formula (Var 1) (Var 0)) (hcs_equinumerous_formula (Var 0) (Var 2))).
Definition hcs_multiplication_template :=
  Ex (And (hcs_product_formula (Var 1) (Var 2) (Var 0)) (hcs_equinumerous_formula (Var 0) (Var 3))).
Definition hcs_addition_template :=
  Ex (And (hcs_coproduct_formula (Var 1) (Var 2) (Var 0) (Var 4) (Var 5))
    (hcs_equinumerous_formula (Var 0) (Var 3))).

Ltac hcs_operation_semantics M classic :=
  hss_denote_with M classic ltac:(
    first [progress setoid_rewrite (hcs_adjoin_formula_denote M classic)
      |progress setoid_rewrite hss_subset_denote
      |progress setoid_rewrite (hss_pow_formula_denote M classic)
      |progress setoid_rewrite (hcs_product_formula_denote M classic)
      |progress setoid_rewrite (hcs_coproduct_formula_denote M classic)
      |progress setoid_rewrite (hcs_equinumerous_formula_denote M classic)]).

Theorem hcs_successor_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_successor_template <-> hcs_successor M (rho 0) (rho 1).
Proof. unfold hcs_successor_template,hcs_successor. hcs_operation_semantics M classic. reflexivity. Qed.
Theorem hcs_order_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_order_template <-> hcs_order M (rho 0) (rho 1).
Proof. unfold hcs_order_template,hcs_order. hcs_operation_semantics M classic. reflexivity. Qed.
Theorem hcs_exponent_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_exponent_template <-> hcs_exponent M (rho 0) (rho 1).
Proof. unfold hcs_exponent_template,hcs_exponent. hcs_operation_semantics M classic. reflexivity. Qed.
Theorem hcs_multiplication_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_multiplication_template <-> hcs_multiplication M (rho 0) (rho 1) (rho 2).
Proof. unfold hcs_multiplication_template,hcs_multiplication. hcs_operation_semantics M classic. reflexivity. Qed.
Theorem hcs_addition_template_denote M (classic : h_classical) rho :
  hs_formula_denote M rho hcs_addition_template <->
  hcs_addition M (rho 3) (rho 4) (rho 0) (rho 1) (rho 2).
Proof. unfold hcs_addition_template,hcs_addition. hcs_operation_semantics M classic. reflexivity. Qed.

Theorem hcs_operation_templates_language :
  formula_wf TH hcs_successor_template = true /\ formula_wf TH hcs_order_template = true /\
  formula_wf TH hcs_exponent_template = true /\ formula_wf TH hcs_multiplication_template = true /\
  formula_wf TH hcs_addition_template = true.
Proof. vm_compute. auto. Qed.
Theorem hcs_operation_templates_scoped :
  scoped 2 hcs_successor_template = true /\ scoped 2 hcs_order_template = true /\
  scoped 2 hcs_exponent_template = true /\ scoped 3 hcs_multiplication_template = true /\
  scoped 5 hcs_addition_template = true.
Proof. vm_compute. auto. Qed.

Theorem hcs_core_no_self M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws)
    (regularity_laws : h_regularity_laws) : hs_model M -> forall a,
  hss_rank_core M a -> ~ hs_membership M a a.
Proof.
  intros HM a Ha Haa.
  destruct (hcs_pair_core_exists M classic rank_laws trichotomy_laws HM a a Ha Ha) as [s [Hs Hsingle]].
  pose proof (hcs_pair_left M HM a a s Hsingle) as Has.
  destruct (hss_model_regularity M classic regularity_laws HM s (ex_intro _ a Has)) as [y [Hys Hmin]].
  assert (Eya : hs_equality M y a) by (destruct (proj1 (Hsingle y) Hys); assumption).
  apply (Hmin a); [|exact Has].
  apply (proj2 (hs_model_membership_congruent M classic HM a a y a (hs_model_reflexive M HM a) Eya)). exact Haa.
Qed.

Theorem hcs_equinumerous_empty M : forall a b,
  hcs_equinumerous M a b -> (hss_empty M a <-> hss_empty M b).
Proof.
  intros a b [f Hf]. split.
  - intros Ha y Hy. destruct (hcb_surjective M f a b Hf y Hy) as [x [Hx Hxy]]. exact (Ha x Hx).
  - intros Hb x Hx. destruct (hcf_total M f a b (hcb_function M f a b Hf) x Hx) as [y [Hy Hxy]]. exact (Hb y Hy).
Qed.

Theorem hcs_successor_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a,
  hss_rank_core M a -> exists b, hss_rank_core M b /\ hcs_successor M a b.
Proof.
  intros HM a Ha. destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy_laws HM a a Ha Ha)
    as [b [Hb Hab]]. exists b. split; [exact Hb|]. exists b. split; [exact Hab|].
  exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM b Hb).
Qed.
Theorem hcs_exponent_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a,
  hss_rank_core M a -> exists b, hss_rank_core M b /\ hcs_exponent M a b.
Proof.
  intros HM a Ha. destruct (hss_rank_core_pow_total M classic rank_laws HM a Ha) as [b [Hab Hb]].
  exists b. split; [exact Hb|]. exists b. split; [exact Hab|].
  exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM b Hb).
Qed.
Theorem hcs_multiplication_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall a b,
  hss_rank_core M a -> hss_rank_core M b -> exists c, hss_rank_core M c /\ hcs_multiplication M a b c.
Proof.
  intros HM a b Ha Hb. destruct (hcs_product_core_exists M classic rank_laws trichotomy_laws HM a b Ha Hb)
    as [c [Hc Hprod]]. exists c. split; [exact Hc|]. exists c. split; [exact Hprod|].
  exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM c Hc).
Qed.
Theorem hcs_addition_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws)
    (trichotomy_laws : h_ordinal_trichotomy_laws) : hs_model M -> forall tag0 tag1 a b,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> hss_rank_core M a -> hss_rank_core M b ->
  exists c, hss_rank_core M c /\ hcs_addition M tag0 tag1 a b c.
Proof.
  intros HM tag0 tag1 a b Ht0 Ht1 Ha Hb.
  destruct (hcs_coproduct_core_exists M classic rank_laws trichotomy_laws HM tag0 tag1 a b Ht0 Ht1 Ha Hb)
    as [c [Hc Hcoprod]]. exists c. split; [exact Hc|]. exists c. split; [exact Hcoprod|].
  exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy_laws HM c Hc).
Qed.

Print Assumptions hcs_coproduct_core_exists.
Print Assumptions hcs_successor_template_denote.
Print Assumptions hcs_addition_template_denote.
Print Assumptions hcs_core_no_self.
Print Assumptions hcs_successor_total.
Print Assumptions hcs_exponent_total.
Print Assumptions hcs_multiplication_total.
Print Assumptions hcs_addition_total.
