(** Choice-free semantics for the original functional EA syntax. Operations
    are total graphs functional modulo equality. No representatives or choice
    function are selected; atoms quantify over their term evaluations. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Setoid Morphisms.
From Hw Require Import Syntax Hilbert Theories.
Unset Implicit Arguments.

Record ea_rel_structure : Type := {
  er_carrier : Type;
  er_equality : er_carrier -> er_carrier -> Prop;
  er_zero : er_carrier -> Prop;
  er_successor : er_carrier -> er_carrier -> Prop;
  er_exponent : er_carrier -> er_carrier -> Prop;
  er_addition : er_carrier -> er_carrier -> er_carrier -> Prop;
  er_multiplication : er_carrier -> er_carrier -> er_carrier -> Prop;
  er_order : er_carrier -> er_carrier -> Prop;
  er_default : er_carrier
}.

Definition er_unary M f :=
  match f with 0 => er_successor M | _ => er_exponent M end.
Definition er_binary M f :=
  match f with 0 => er_addition M | _ => er_multiplication M end.

Record er_algebra (M : ea_rel_structure) : Prop := {
  er_eq_refl : forall x, er_equality M x x;
  er_eq_sym : forall x y, er_equality M x y -> er_equality M y x;
  er_eq_trans : forall x y z, er_equality M x y -> er_equality M y z -> er_equality M x z;
  er_zero_total : exists z, er_zero M z;
  er_zero_unique : forall x y, er_zero M x -> er_zero M y -> er_equality M x y;
  er_zero_proper : forall x y, er_equality M x y -> (er_zero M x <-> er_zero M y);
  er_unary_total : forall f x, exists y, er_unary M f x y;
  er_unary_unique : forall f x y z,
    er_unary M f x y -> er_unary M f x z -> er_equality M y z;
  er_unary_proper : forall f x x' y y',
    er_equality M x x' -> er_equality M y y' ->
    (er_unary M f x y <-> er_unary M f x' y');
  er_binary_total : forall f x y, exists z, er_binary M f x y z;
  er_binary_unique : forall f x y z w,
    er_binary M f x y z -> er_binary M f x y w -> er_equality M z w;
  er_binary_proper : forall f x x' y y' z z',
    er_equality M x x' -> er_equality M y y' -> er_equality M z z' ->
    (er_binary M f x y z <-> er_binary M f x' y' z');
  er_order_proper : forall x x' y y',
    er_equality M x x' -> er_equality M y y' ->
    (er_order M x y <-> er_order M x' y')
}.

Definition er_valuation M := nat -> er_carrier M.
Definition er_extend M (x : er_carrier M) (rho : er_valuation M) : er_valuation M :=
  fun n => match n with 0 => x | S k => rho k end.

Fixpoint er_term_denote M (rho : er_valuation M) (t : term) (v : er_carrier M) : Prop :=
  match t with
  | Var n => er_equality M (rho n) v
  | Fn0 _ => er_zero M v
  | Fn1 f a => exists x, er_term_denote M rho a x /\ er_unary M f x v
  | Fn2 f a b => exists x y,
      er_term_denote M rho a x /\ er_term_denote M rho b y /\ er_binary M f x y v
  end.

Fixpoint er_formula_denote M (rho : er_valuation M) (p : formula) : Prop :=
  match p with
  | Eq a b => exists x y,
      er_term_denote M rho a x /\ er_term_denote M rho b y /\ er_equality M x y
  | Rel1 _ _ => False
  | Rel2 r a b => if Nat.eqb r 0 then exists x y,
      er_term_denote M rho a x /\ er_term_denote M rho b y /\ er_order M x y else False
  | Rel3 _ _ _ _ => False
  | Imp p q => er_formula_denote M rho p -> er_formula_denote M rho q
  | Not p => ~ er_formula_denote M rho p
  | All p => forall x, er_formula_denote M (er_extend M x rho) p
  end.

Lemma er_term_output_proper M (A : er_algebra M) rho t x y :
  er_equality M x y -> (er_term_denote M rho t x <-> er_term_denote M rho t y).
Proof.
  intro E. destruct t; cbn.
  - split; intro H; eapply er_eq_trans; eauto. now apply er_eq_sym.
  - now apply er_zero_proper.
  - split; intros [u [Hu H]]; exists u; split; [exact Hu| |exact Hu|].
    + apply (proj1 (er_unary_proper M A n u u x y (er_eq_refl M A u) E)), H.
    + apply (proj2 (er_unary_proper M A n u u x y (er_eq_refl M A u) E)), H.
  - split; intros [u [v [Hu [Hv H]]]]; exists u, v; split; [exact Hu| |exact Hu|];
      split; [exact Hv| |exact Hv|].
    + apply (proj1 (er_binary_proper M A n u u v v x y
        (er_eq_refl M A u) (er_eq_refl M A v) E)), H.
    + apply (proj2 (er_binary_proper M A n u u v v x y
        (er_eq_refl M A u) (er_eq_refl M A v) E)), H.
Qed.

Theorem er_term_total M (A : er_algebra M) rho t :
  exists v, er_term_denote M rho t v.
Proof.
  induction t; cbn.
  - exists (rho n). apply er_eq_refl, A.
  - apply er_zero_total, A.
  - destruct IHt as [x Hx]. destruct (er_unary_total M A n x) as [y Hy].
    exists y, x. auto.
  - destruct IHt1 as [x Hx], IHt2 as [y Hy].
    destruct (er_binary_total M A n x y) as [z Hz]. exists z, x, y. auto.
Qed.

Theorem er_term_unique M (A : er_algebra M) rho t x y :
  er_term_denote M rho t x -> er_term_denote M rho t y -> er_equality M x y.
Proof.
  revert x y. induction t; intros x y; cbn.
  - intros Hx Hy. eapply er_eq_trans; [exact A| |exact Hy]. now apply er_eq_sym.
  - apply er_zero_unique, A.
  - intros [u [Hu Hx]] [v [Hv Hy]].
    eapply er_unary_unique; [exact A|exact Hx|].
    apply (proj2 (er_unary_proper M A n u v y y (IHt _ _ Hu Hv) (er_eq_refl M A y))). exact Hy.
  - intros [u [v [Hu [Hv Hx]]]] [w [z [Hw [Hz Hy]]]].
    eapply er_binary_unique; [exact A|exact Hx|].
    apply (proj2 (er_binary_proper M A n u w v z y y
      (IHt1 _ _ Hu Hw) (IHt2 _ _ Hv Hz) (er_eq_refl M A y))). exact Hy.
Qed.

Theorem er_term_valuation_proper M (A : er_algebra M) rho tau t :
  (forall n, er_equality M (rho n) (tau n)) -> forall v,
  er_term_denote M rho t v <-> er_term_denote M tau t v.
Proof.
  intro E. induction t; intro v; cbn.
  - split; intro H.
    + eapply er_eq_trans; [exact A| |exact H]. apply er_eq_sym; [exact A|apply E].
    + eapply er_eq_trans; [exact A|apply E|exact H].
  - reflexivity.
  - setoid_rewrite IHt. reflexivity.
  - setoid_rewrite IHt1. setoid_rewrite IHt2. reflexivity.
Qed.

Theorem er_term_denote_ren M rho f t v :
  er_term_denote M rho (ren_term f t) v <->
  er_term_denote M (fun n => rho (f n)) t v.
Proof.
  revert v. induction t; intro v; cbn; try reflexivity.
  - setoid_rewrite IHt. reflexivity.
  - setoid_rewrite IHt1. setoid_rewrite IHt2. reflexivity.
Qed.

Theorem er_term_denote_subst M (A : er_algebra M) rho tau sigma t :
  (forall n, er_term_denote M rho (sigma n) (tau n)) -> forall v,
  er_term_denote M rho (subst_term sigma t) v <-> er_term_denote M tau t v.
Proof.
  intro Hsigma. induction t; intro v; cbn.
  - split; intro H.
    + exact (er_term_unique M A rho (sigma n) (tau n) v (Hsigma n) H).
    + apply (proj1 (er_term_output_proper M A rho (sigma n) (tau n) v H)), Hsigma.
  - reflexivity.
  - setoid_rewrite IHt. reflexivity.
  - setoid_rewrite IHt1. setoid_rewrite IHt2. reflexivity.
Qed.

Theorem er_formula_valuation_proper M (A : er_algebra M) p rho tau :
  (forall n, er_equality M (rho n) (tau n)) ->
  (er_formula_denote M rho p <-> er_formula_denote M tau p).
Proof.
  revert rho tau. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau E; cbn; try tauto.
  - setoid_rewrite (er_term_valuation_proper M A rho tau a E).
    setoid_rewrite (er_term_valuation_proper M A rho tau b E). reflexivity.
  - destruct (Nat.eqb r 0); [|reflexivity].
    setoid_rewrite (er_term_valuation_proper M A rho tau a E).
    setoid_rewrite (er_term_valuation_proper M A rho tau b E). reflexivity.
  - now rewrite (IHp rho tau E), (IHq rho tau E).
  - now rewrite (IHp rho tau E).
  - assert (Ex : forall x n, er_equality M (er_extend M x rho n) (er_extend M x tau n)).
    { intros x [|n]; cbn; [apply er_eq_refl, A|apply E]. }
    split; intros H x; apply (IHp _ _ (Ex x)); apply H.
Qed.

Theorem er_formula_denote_ren M (A : er_algebra M) rho f p :
  er_formula_denote M rho (ren f p) <->
  er_formula_denote M (fun n => rho (f n)) p.
Proof.
  revert rho f. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho f; cbn; try tauto.
  - setoid_rewrite er_term_denote_ren. reflexivity.
  - destruct (Nat.eqb r 0); [|reflexivity]. setoid_rewrite er_term_denote_ren. reflexivity.
  - now rewrite IHp, IHq.
  - now rewrite IHp.
  - split; intros H x.
    + specialize (H x). apply (proj1 (IHp _ _)) in H.
      eapply er_formula_valuation_proper; [exact A| |exact H].
      intros [|n]; cbn; apply er_eq_refl, A.
    + apply (proj2 (IHp _ _)).
      eapply er_formula_valuation_proper; [exact A| |exact (H x)].
      intros [|n]; cbn; apply er_eq_refl, A.
Qed.

Theorem er_formula_denote_subst M (A : er_algebra M) rho tau sigma p :
  (forall n, er_term_denote M rho (sigma n) (tau n)) ->
  (er_formula_denote M rho (subst sigma p) <-> er_formula_denote M tau p).
Proof.
  revert rho tau sigma. induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros rho tau sigma Hsigma; cbn; try tauto.
  - setoid_rewrite (er_term_denote_subst M A rho tau sigma a Hsigma).
    setoid_rewrite (er_term_denote_subst M A rho tau sigma b Hsigma). reflexivity.
  - destruct (Nat.eqb r 0); [|reflexivity].
    setoid_rewrite (er_term_denote_subst M A rho tau sigma a Hsigma).
    setoid_rewrite (er_term_denote_subst M A rho tau sigma b Hsigma). reflexivity.
  - now rewrite (IHp rho tau sigma Hsigma), (IHq rho tau sigma Hsigma).
  - now rewrite (IHp rho tau sigma Hsigma).
  - assert (Hx : forall x n, er_term_denote M (er_extend M x rho)
      (up_subst sigma n) (er_extend M x tau n)).
    { intros x [|n]; cbn [up_subst er_extend er_term_denote].
      - apply er_eq_refl, A.
      - apply (proj2 (er_term_denote_ren M (er_extend M x rho) S (sigma n) (tau n))).
        exact (Hsigma n). }
    split; intros H x; apply (IHp _ _ _ (Hx x)), H.
Qed.

Lemma er_and_denote M (classical : forall P : Prop, ~ ~ P -> P) rho p q :
  er_formula_denote M rho (And p q) <->
  er_formula_denote M rho p /\ er_formula_denote M rho q.
Proof. cbn. split; intro H; [split; apply classical; tauto|tauto]. Qed.
Lemma er_or_denote M (classical : forall P : Prop, ~ ~ P -> P) rho p q :
  er_formula_denote M rho (Or p q) <->
  er_formula_denote M rho p \/ er_formula_denote M rho q.
Proof. cbn. split; intro H; [apply classical; tauto|tauto]. Qed.
Lemma er_iff_denote M (classical : forall P : Prop, ~ ~ P -> P) rho p q :
  er_formula_denote M rho (Iff p q) <->
  (er_formula_denote M rho p <-> er_formula_denote M rho q).
Proof. unfold Iff. rewrite er_and_denote by exact classical. reflexivity. Qed.
Lemma er_ex_denote M (classical : forall P : Prop, ~ ~ P -> P) rho p :
  er_formula_denote M rho (Ex p) <->
  exists x, er_formula_denote M (er_extend M x rho) p.
Proof.
  cbn. split; intro H.
  - apply classical. intros Hnone. apply H. intros x Hx. apply Hnone. now exists x.
  - destruct H as [x Hx]. intro Hnone. exact (Hnone x Hx).
Qed.

Lemma er_eq_values M (A : er_algebra M) rho a b x y :
  er_term_denote M rho a x -> er_term_denote M rho b y ->
  (er_formula_denote M rho (Eq a b) <-> er_equality M x y).
Proof.
  intros Hx Hy. cbn. split.
  - intros [u [v [Hu [Hv E]]]].
    eapply er_eq_trans; [exact A|exact (er_term_unique M A rho a x u Hx Hu)|].
    eapply er_eq_trans; [exact A|exact E|]. exact (er_term_unique M A rho b v y Hv Hy).
  - intro E. exists x, y. auto.
Qed.

Lemma er_le_values M (A : er_algebra M) rho a b x y :
  er_term_denote M rho a x -> er_term_denote M rho b y ->
  (er_formula_denote M rho (le a b) <-> er_order M x y).
Proof.
  intros Hx Hy. cbn. split.
  - intros [u [v [Hu [Hv E]]]].
    apply (proj1 (er_order_proper M A u x v y
      (er_term_unique M A rho a u x Hu Hx) (er_term_unique M A rho b v y Hv Hy))), E.
  - intro E. exists x, y. auto.
Qed.

Lemma er_equal_term_evaluations M (A : er_algebra M) rho a b :
  er_formula_denote M rho (Eq a b) -> forall x,
  er_term_denote M rho a x <-> er_term_denote M rho b x.
Proof.
  intro He. destruct (er_term_total M A rho a) as [u Hu].
  destruct (er_term_total M A rho b) as [v Hv].
  pose proof (proj1 (er_eq_values M A rho a b u v Hu Hv) He) as E.
  intro x. split; intro Hx.
  - assert (Evx : er_equality M v x).
    { eapply er_eq_trans; [exact A| |exact (er_term_unique M A rho a u x Hu Hx)].
      now apply er_eq_sym. }
    exact (proj1 (er_term_output_proper M A rho b v x Evx) Hv).
  - assert (Eux : er_equality M u x).
    { eapply er_eq_trans; [exact A|exact E|exact (er_term_unique M A rho b v x Hv Hx)]. }
    exact (proj1 (er_term_output_proper M A rho a u x Eux) Hu).
Qed.

Lemma er_eq_same_value M (A : er_algebra M) rho a b x :
  er_term_denote M rho a x -> er_term_denote M rho b x ->
  er_formula_denote M rho (Eq a b).
Proof. intros Ha Hb. exists x, x. repeat split; auto. apply er_eq_refl, A. Qed.

Lemma er_eq_reflexive M (A : er_algebra M) rho a :
  er_formula_denote M rho (Eq a a).
Proof. destruct (er_term_total M A rho a) as [x Hx]. eapply er_eq_same_value; eauto. Qed.

Lemma er_eq_euclidean M (A : er_algebra M) rho a b c :
  er_formula_denote M rho (Eq a b) -> er_formula_denote M rho (Eq a c) ->
  er_formula_denote M rho (Eq b c).
Proof.
  destruct (er_term_total M A rho a) as [x Hx].
  destruct (er_term_total M A rho b) as [y Hy].
  destruct (er_term_total M A rho c) as [z Hz].
  rewrite (er_eq_values M A rho a b x y Hx Hy),
    (er_eq_values M A rho a c x z Hx Hz), (er_eq_values M A rho b c y z Hy Hz).
  intros Hxy Hxz. eapply er_eq_trans; [exact A| |exact Hxz]. now apply er_eq_sym.
Qed.

Lemma er_fn1_congruence M (A : er_algebra M) rho f a b :
  er_formula_denote M rho (Eq a b) ->
  er_formula_denote M rho (Eq (Fn1 f a) (Fn1 f b)).
Proof.
  intro H. destruct (er_term_total M A rho a) as [x Hx].
  destruct (er_unary_total M A f x) as [y Hy].
  apply (er_eq_same_value M A rho _ _ y).
  - exists x. auto.
  - exists x. split; [apply (proj1 (er_equal_term_evaluations M A rho a b H x)), Hx|exact Hy].
Qed.

Lemma er_fn2_congruence M (A : er_algebra M) rho f a b c d :
  er_formula_denote M rho (Eq a b) -> er_formula_denote M rho (Eq c d) ->
  er_formula_denote M rho (Eq (Fn2 f a c) (Fn2 f b d)).
Proof.
  intros H1 H2. destruct (er_term_total M A rho a) as [x Hx].
  destruct (er_term_total M A rho c) as [y Hy].
  destruct (er_binary_total M A f x y) as [z Hz].
  apply (er_eq_same_value M A rho _ _ z).
  - exists x, y. auto.
  - exists x, y. split; [apply (proj1 (er_equal_term_evaluations M A rho a b H1 x)), Hx|].
    split; [apply (proj1 (er_equal_term_evaluations M A rho c d H2 y)), Hy|exact Hz].
Qed.

Lemma er_rel2_congruence M (A : er_algebra M) rho r a b c d :
  er_formula_denote M rho (Eq a b) -> er_formula_denote M rho (Eq c d) ->
  (er_formula_denote M rho (Rel2 r a c) <-> er_formula_denote M rho (Rel2 r b d)).
Proof.
  intros H1 H2. cbn. destruct (Nat.eqb r 0); [|reflexivity].
  setoid_rewrite (er_equal_term_evaluations M A rho a b H1).
  setoid_rewrite (er_equal_term_evaluations M A rho c d H2). reflexivity.
Qed.

Definition er_base_substitution a b n :=
  match n with 0 => a | 1 => b | _ => Var n end.
Lemma er_base_template_subst index a b :
  option_map (subst (er_base_substitution a b)) (ea_base_formula index (Var 0) (Var 1)) =
  ea_base_formula index a b.
Proof.
  destruct index as [|[|[|[|[|[|[|[|[|[|[|index]]]]]]]]]]]; reflexivity.
Qed.

Record er_model (M : ea_rel_structure) : Prop := {
  er_model_algebra : er_algebra M;
  er_model_base : forall index p, ea_base_formula index (Var 0) (Var 1) = Some p ->
    forall rho, er_formula_denote M rho p;
  er_model_induction : forall p, delta0b TEA p = true ->
    forall rho, er_formula_denote M rho (induction_formula p)
}.

Theorem er_base_instances M (A : er_algebra M)
    (HB : forall index p, ea_base_formula index (Var 0) (Var 1) = Some p ->
      forall rho, er_formula_denote M rho p) index a b p :
  ea_base_formula index a b = Some p -> forall rho, er_formula_denote M rho p.
Proof.
  intros H rho. destruct (er_term_total M A rho a) as [x Hx].
  destruct (er_term_total M A rho b) as [y Hy].
  pose (tau := fun n => match n with 0 => x | 1 => y | _ => rho n end).
  assert (Hsigma : forall n, er_term_denote M rho (er_base_substitution a b n) (tau n)).
  { intros [|[|n]]; cbn [er_base_substitution tau]; [exact Hx|exact Hy|apply er_eq_refl, A]. }
  pose proof (er_base_template_subst index a b) as E.
  destruct (ea_base_formula index (Var 0) (Var 1)) as [q|] eqn:Hq;
    rewrite H in E; cbn in E; [|discriminate].
  inversion E; subst p.
  apply (proj2 (er_formula_denote_subst M A rho tau _ q Hsigma)). exact (HB index q Hq tau).
Qed.

Lemma er_instantiate M (A : er_algebra M) rho p t :
  (forall x, er_formula_denote M (er_extend M x rho) p) ->
  er_formula_denote M rho (subst0 t p).
Proof.
  intro H. destruct (er_term_total M A rho t) as [x Hx]. unfold subst0.
  assert (Hsigma : forall n, er_term_denote M rho (single t n) (er_extend M x rho n)).
  { intros [|n]; cbn [single er_extend er_term_denote]; [exact Hx|apply er_eq_refl, A]. }
  apply (proj2 (er_formula_denote_subst M A rho (er_extend M x rho) (single t) p Hsigma)), H.
Qed.

Theorem er_raw_axiom_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (HM : er_model M) tag p : raw_axiom TEA tag = Some p ->
  forall rho, er_formula_denote M rho p.
Proof.
  pose (A := er_model_algebra M HM).
  destruct tag; cbn [raw_axiom is_ea is_h is_hfinite guard]; intro H;
    try discriminate; try (inversion H; subst p; clear H); intro rho.
  - cbn. tauto.
  - cbn. tauto.
  - cbn. intros H1 H2. apply classical. intro Hnp. exact (H1 Hnp H2).
  - cbn. intros H1 H2 x. apply H1, H2.
  - cbn. intros Hp x. apply (proj2 (er_formula_denote_ren M A (er_extend M x rho) S _)), Hp.
  - cbn. apply er_instantiate, A.
  - apply er_eq_reflexive, A.
  - cbn [er_formula_denote]. apply er_eq_euclidean, A.
  - cbn [er_formula_denote]. apply er_fn1_congruence, A.
  - cbn [er_formula_denote]. apply er_fn2_congruence, A.
  - cbn [er_formula_denote]. intros _. apply (proj2 (er_iff_denote M classical rho _ _)). reflexivity.
  - cbn [er_formula_denote]. intros H1 H2. apply (proj2 (er_iff_denote M classical rho _ _)).
    exact (er_rel2_congruence M A rho r a b c d H1 H2).
  - cbn [er_formula_denote]. intros _ _ _. apply (proj2 (er_iff_denote M classical rho _ _)). reflexivity.
  - eapply er_base_instances; [exact A|exact (er_model_base M HM)|exact H].
  - unfold guard in H. cbn [andb] in H.
    destruct (delta0b TEA p0) eqn:Hd; [|discriminate]. inversion H; subst p.
    exact (er_model_induction M HM p0 Hd rho).
Qed.

Theorem er_axiom_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (HM : er_model M) tag p : axiom_formula TEA tag = Some p ->
  forall rho, er_formula_denote M rho p.
Proof.
  unfold axiom_formula. destruct (raw_axiom TEA tag) as [q|] eqn:Hq; [|discriminate].
  intro H. apply guard_some in H as [_ E]. subst p. exact (er_raw_axiom_sound M classical HM tag q Hq).
Qed.

Theorem er_provable_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (HM : er_model M) p : Provable TEA p -> forall rho, er_formula_denote M rho p.
Proof.
  intro H. induction H; intro rho.
  - eapply er_axiom_sound; eauto.
  - exact (IHderives1 rho (IHderives2 rho)).
  - intros x. apply IHderives.
Qed.

Theorem er_checked_sound M (classical : forall P : Prop, ~ ~ P -> P)
    (HM : er_model M) d p : check_proof TEA d p = true ->
    forall rho, er_formula_denote M rho p.
Proof. intro H. apply er_provable_sound; [exact classical|exact HM|]. now apply object_checker_sound in H. Qed.

Print Assumptions er_term_total.
Print Assumptions er_term_unique.
Print Assumptions er_formula_denote_subst.
Print Assumptions er_base_instances.
Print Assumptions er_provable_sound.
Print Assumptions er_checked_sound.
