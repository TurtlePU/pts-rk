(** Exact set representatives for arithmetic terms, defined by actual H
    formulas. Canonical graph witnesses of core inputs all remain in the core. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Setoid.
From Hw Require Import Syntax Theories RelationalInterpretation HOrdinalGraphs
  HSetSemantics HSetoidSemantics HSetoidFacts HSetoidRankCore HSetoidFiniteRank
  HSetoidCardinalSets HSetoidCardinalRelations HSetoidCardinalEquivalence
  HSetoidFiniteSets HSetoidFinitePowerset HSetoidCardinalOperations HSetoidCardinalBijections
  EARelationalSemantics EARelationalModelLaws.
Import ListNotations.
Unset Implicit Arguments.

Definition hce_cardinal_structure (M : h_setoid_structure) tag0 tag1 anchor
    (Hanchor : hss_rank_core M anchor) : ea_rel_structure :=
  {| er_carrier := {a : hs_carrier M | hss_rank_core M a};
     er_equality := fun a b => hcs_equinumerous M (proj1_sig a) (proj1_sig b);
     er_zero := fun a => hss_empty M (proj1_sig a);
     er_successor := fun a b => hcs_successor M (proj1_sig a) (proj1_sig b);
     er_exponent := fun a b => hcs_exponent M (proj1_sig a) (proj1_sig b);
     er_addition := fun a b c => hcs_addition M tag0 tag1 (proj1_sig a) (proj1_sig b) (proj1_sig c);
     er_multiplication := fun a b c => hcs_multiplication M (proj1_sig a) (proj1_sig b) (proj1_sig c);
     er_order := fun a b => hcs_order M (proj1_sig a) (proj1_sig b);
     er_default := exist _ anchor Hanchor |}.

Definition hce_unary_formula f a b :=
  match f with 0 => hcs_adjoin_formula a a b | _ => h_pow_formula a b end.
Definition hce_binary_formula tag0 tag1 f a b c :=
  match f with 0 => hcs_coproduct_formula a b c tag0 tag1 | _ => hcs_product_formula a b c end.
Definition hce_unary M f a b :=
  match f with 0 => hcs_adjoin M a a b | _ => hss_pow M a b end.
Definition hce_binary M tag0 tag1 f a b c :=
  match f with 0 => hcs_coproduct M tag0 tag1 a b c | _ => hcs_product M a b c end.

Fixpoint hce_term M tag0 tag1 (rho : hs_valuation M) t v : Prop :=
  match t with
  | Var n => hs_equality M (rho n) v
  | Fn0 _ => hss_empty M v
  | Fn1 f a => exists x, hce_term M tag0 tag1 rho a x /\ hce_unary M f x v
  | Fn2 f a b => exists x y,
      hce_term M tag0 tag1 rho a x /\ hce_term M tag0 tag1 rho b y /\
      hce_binary M tag0 tag1 f x y v
  end.

(** Slot zero is the result; original source variables start at slot one.
    Tag terms are expressed in the original source-variable environment. *)
Fixpoint hce_term_template tag0 tag1 t : formula :=
  match t with
  | Var n => Eq (Var (S n)) (Var 0)
  | Fn0 _ => empty (Var 0)
  | Fn1 f a => Ex (And (ren (up_ren S) (hce_term_template tag0 tag1 a))
      (hce_unary_formula f (Var 0) (Var 1)))
  | Fn2 f a b => Ex (Ex
      (And (ren (fun n => match n with 0 => 1 | S k => S (S (S k)) end)
                 (hce_term_template tag0 tag1 a))
        (And (ren (fun n => match n with 0 => 0 | S k => S (S (S k)) end)
                   (hce_term_template tag0 tag1 b))
          (hce_binary_formula (ren_term (fun n => S (S (S n))) tag0)
            (ren_term (fun n => S (S (S n))) tag1) f (Var 1) (Var 0) (Var 2)))))
  end.

Lemma hce_unary_formula_denote M (classic : h_classical) rho f a b :
  hs_formula_denote M rho (hce_unary_formula f a b) <->
  hce_unary M f (hs_term_denote M rho a) (hs_term_denote M rho b).
Proof.
  destruct f; cbn [hce_unary_formula hce_unary];
    [apply hcs_adjoin_formula_denote|apply hss_pow_formula_denote]; exact classic.
Qed.
Lemma hce_binary_formula_denote M (classic : h_classical) rho t0 t1 f a b c :
  hs_formula_denote M rho (hce_binary_formula t0 t1 f a b c) <->
  hce_binary M (hs_term_denote M rho t0) (hs_term_denote M rho t1) f
    (hs_term_denote M rho a) (hs_term_denote M rho b) (hs_term_denote M rho c).
Proof.
  destruct f; cbn [hce_binary_formula hce_binary];
    [apply hcs_coproduct_formula_denote|apply hcs_product_formula_denote]; exact classic.
Qed.

Theorem hce_term_template_denote M (classic : h_classical) tag0 tag1 t rho :
  hs_formula_denote M rho (hce_term_template tag0 tag1 t) <->
  hce_term M (hs_term_denote M (fun n => rho (S n)) tag0)
    (hs_term_denote M (fun n => rho (S n)) tag1) (fun n => rho (S n)) t (rho 0).
Proof.
  revert rho. induction t; intro rho; cbn [hce_term_template hce_term].
  - reflexivity.
  - apply hss_empty_denote.
  - rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_and M classic).
    setoid_rewrite hs_formula_denote_ren. setoid_rewrite IHt.
    setoid_rewrite (hce_unary_formula_denote M classic).
    cbn [hs_extend up_ren hs_term_denote]. reflexivity.
  - rewrite (hss_denote_ex M classic). setoid_rewrite (hss_denote_ex M classic).
    repeat setoid_rewrite (hss_denote_and M classic). setoid_rewrite hs_formula_denote_ren.
    setoid_rewrite IHt1. setoid_rewrite IHt2.
    setoid_rewrite (hce_binary_formula_denote M classic).
    setoid_rewrite hs_term_denote_ren. cbn [hs_extend hs_term_denote]. reflexivity.
Qed.

Lemma hce_unary_language f a b : term_wf TH a = true -> term_wf TH b = true ->
  formula_wf TH (hce_unary_formula f a b) = true.
Proof.
  intros Ha Hb. destruct f; cbn [hce_unary_formula].
  - unfold hcs_adjoin_formula. apply h_instance_language; [reflexivity|]. repeat constructor; assumption.
  - now apply h_pow_language.
Qed.
Lemma hce_binary_language t0 t1 f a b c :
  term_wf TH t0 = true -> term_wf TH t1 = true -> term_wf TH a = true ->
  term_wf TH b = true -> term_wf TH c = true -> formula_wf TH (hce_binary_formula t0 t1 f a b c) = true.
Proof.
  intros H0 H1 Ha Hb Hc. destruct f; cbn [hce_binary_formula].
  - unfold hcs_coproduct_formula. apply h_instance_language; [reflexivity|]. repeat constructor; assumption.
  - unfold hcs_product_formula. apply h_instance_language; [reflexivity|]. repeat constructor; assumption.
Qed.

Theorem hce_term_template_language tag0 tag1 t :
  term_wf TH tag0 = true -> term_wf TH tag1 = true ->
  formula_wf TH (hce_term_template tag0 tag1 t) = true.
Proof.
  intros H0 H1. induction t; cbn [hce_term_template formula_wf Ex And]; try reflexivity.
  - rewrite formula_wf_ren, IHt. cbn. apply hce_unary_language; reflexivity.
  - rewrite !formula_wf_ren, IHt1, IHt2. cbn.
    apply hce_binary_language; try reflexivity; now rewrite term_wf_ren.
Qed.

Lemma hce_core_equal M (classic : h_classical) : hs_model M -> forall a b,
  hss_rank_core M a -> hs_equality M a b -> hss_rank_core M b.
Proof.
  intros HM a b Ha E. apply (hss_rank_core_subset_closed M classic HM b a Ha).
  intros z Hz. apply (proj2 (hs_model_membership_congruent M classic HM z z a b
    (hs_model_reflexive M HM z) E)), Hz.
Qed.
Lemma hce_pow_core M (classic : h_classical) (rank_laws : h_rank_core_laws) :
  hs_model M -> forall a p, hss_rank_core M a -> hss_pow M a p -> hss_rank_core M p.
Proof.
  intros HM a p Ha Hp. destruct (hss_rank_core_pow_total M classic rank_laws HM a Ha) as [q [Hq Hcore]].
  apply (hce_core_equal M classic HM q p Hcore). exact (hss_pow_unique M classic HM a q p Hq Hp).
Qed.

Theorem hce_term_total M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws) :
  hs_model M -> forall tag0 tag1 rho t,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> (forall n, hss_rank_core M (rho n)) ->
  exists v, hss_rank_core M v /\ hce_term M tag0 tag1 rho t v.
Proof.
  intros HM tag0 tag1 rho t H0 H1 Hrho. induction t; cbn [hce_term].
  - exists (rho n). split; [apply Hrho|now apply hs_model_reflexive].
  - exact (hcs_empty_core_exists M classic HM (rho 0) (Hrho 0)).
  - destruct IHt as [x [Hx Heval]]. destruct n; cbn [hce_unary].
    + destruct (hcs_adjoin_core_exists M classic rank_laws trichotomy HM x x Hx Hx) as [v [Hv Hs]].
      exists v. split; [exact Hv|]. exists x. auto.
    + destruct (hss_rank_core_pow_total M classic rank_laws HM x Hx) as [v [Hs Hv]].
      exists v. split; [exact Hv|]. exists x. auto.
  - destruct IHt1 as [x [Hx Hex]], IHt2 as [y [Hy Hey]]. destruct n; cbn [hce_binary].
    + destruct (hcs_coproduct_core_exists M classic rank_laws trichotomy HM tag0 tag1 x y H0 H1 Hx Hy)
        as [v [Hv Hs]]. exists v. split; [exact Hv|]. exists x, y. auto.
    + destruct (hcs_product_core_exists M classic rank_laws trichotomy HM x y Hx Hy)
        as [v [Hv Hs]]. exists v. split; [exact Hv|]. exists x, y. auto.
Qed.

Theorem hce_term_core M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws) :
  hs_model M -> forall tag0 tag1 rho t,
  hss_rank_core M tag0 -> hss_rank_core M tag1 -> (forall n, hss_rank_core M (rho n)) ->
  forall v, hce_term M tag0 tag1 rho t v -> hss_rank_core M v.
Proof.
  intros HM tag0 tag1 rho t H0 H1 Hrho. induction t; intros v H; cbn [hce_term] in H.
  - exact (hce_core_equal M classic HM (rho n) v (Hrho n) H).
  - apply (hss_rank_core_subset_closed M classic HM v (rho 0) (Hrho 0)).
    intros z Hz. exfalso. exact (H z Hz).
  - destruct H as [x [Hx Hs]]. specialize (IHt x Hx). destruct n; cbn [hce_unary] in Hs.
    + exact (hcs_adjoin_core M classic rank_laws trichotomy HM x x v IHt IHt Hs).
    + exact (hce_pow_core M classic rank_laws HM x v IHt Hs).
  - destruct H as [x [y [Hx [Hy Hs]]]]. specialize (IHt1 x Hx). specialize (IHt2 y Hy).
    destruct n; cbn [hce_binary] in Hs.
    + exact (hcs_coproduct_core M classic rank_laws trichotomy HM tag0 tag1 x y v H0 H1 IHt1 IHt2 Hs).
    + exact (hcs_product_core M classic rank_laws trichotomy HM x y v IHt1 IHt2 Hs).
Qed.

Lemma hce_unary_relational M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) f x y
    (Hx : hss_rank_core M x) (Hy : hss_rank_core M y) :
  hce_unary M f x y ->
  er_unary (hce_cardinal_structure M tag0 tag1 anchor Hanchor) f (exist _ x Hx) (exist _ y Hy).
Proof.
  intro H. destruct f; cbn [er_unary hce_cardinal_structure er_successor er_exponent hcs_successor hcs_exponent];
    exists y; split; [exact H| |exact H|];
    exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy HM y Hy).
Qed.
Lemma hce_binary_relational M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor) f x y z
    (Hx : hss_rank_core M x) (Hy : hss_rank_core M y) (Hz : hss_rank_core M z) :
  hce_binary M tag0 tag1 f x y z ->
  er_binary (hce_cardinal_structure M tag0 tag1 anchor Hanchor) f (exist _ x Hx) (exist _ y Hy) (exist _ z Hz).
Proof.
  intro H. destruct f; cbn [er_binary hce_cardinal_structure er_addition er_multiplication
      hcs_addition hcs_multiplication];
    exists z; split; [exact H| |exact H|];
    exact (hcs_equinumerous_reflexive M classic rank_laws trichotomy HM z Hz).
Qed.

Theorem hce_term_relational M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) t :
  forall v (Hv : hss_rank_core M v),
  hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) t v ->
  er_term_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho t (exist _ v Hv).
Proof.
  induction t; intros v Hv H; cbn [hce_term] in H; cbn [er_term_denote].
  - exact (hcs_equinumerous_of_equal M classic rank_laws trichotomy HM _ v (proj2_sig (rho n)) H).
  - exact H.
  - destruct H as [x [Hx Hs]].
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ t H0 H1
      (fun n => proj2_sig (rho n)) x Hx) as Hxc.
    exists (exist _ x Hxc). split; [apply IHt, Hx|].
    exact (hce_unary_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor n x v Hxc Hv Hs).
  - destruct H as [x [y [Hx [Hy Hs]]]].
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ t1 H0 H1
      (fun n => proj2_sig (rho n)) x Hx) as Hxc.
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ t2 H0 H1
      (fun n => proj2_sig (rho n)) y Hy) as Hyc.
    exists (exist _ x Hxc), (exist _ y Hyc). split; [apply IHt1, Hx|].
    split; [apply IHt2, Hy|].
    exact (hce_binary_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor n x y v Hxc Hyc Hv Hs).
Qed.

Theorem hce_term_relational_iff M (classic : h_classical)
    (rank_laws : h_rank_core_laws) (trichotomy : h_ordinal_trichotomy_laws)
    (HM : hs_model M) tag0 tag1 anchor (Hanchor : hss_rank_core M anchor)
    (H0 : hss_rank_core M tag0) (H1 : hss_rank_core M tag1)
    (A : er_algebra (hce_cardinal_structure M tag0 tag1 anchor Hanchor))
    (rho : er_valuation (hce_cardinal_structure M tag0 tag1 anchor Hanchor)) t v :
  er_term_denote (hce_cardinal_structure M tag0 tag1 anchor Hanchor) rho t v <->
  exists w, hce_term M tag0 tag1 (fun n => proj1_sig (rho n)) t w /\
    hcs_equinumerous M w (proj1_sig v).
Proof.
  split.
  - intro H. destruct (hce_term_total M classic rank_laws trichotomy HM tag0 tag1 _ t H0 H1
      (fun n => proj2_sig (rho n))) as [w [Hw Heval]].
    exists w. split; [exact Heval|].
    exact (er_term_unique _ A rho t (exist _ w Hw) v
      (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho t w Hw Heval) H).
  - intros [w [Heval E]].
    pose proof (hce_term_core M classic rank_laws trichotomy HM tag0 tag1 _ t H0 H1
      (fun n => proj2_sig (rho n)) w Heval) as Hw.
    apply (proj1 (er_term_output_proper _ A rho t (exist _ w Hw) v E)).
    exact (hce_term_relational M classic rank_laws trichotomy HM tag0 tag1 anchor Hanchor H0 H1 rho t w Hw Heval).
Qed.

Print Assumptions hce_term_template_denote.
Print Assumptions hce_term_template_language.
Print Assumptions hce_term_total.
Print Assumptions hce_term_core.
Print Assumptions hce_term_relational.
Print Assumptions hce_term_relational_iff.
