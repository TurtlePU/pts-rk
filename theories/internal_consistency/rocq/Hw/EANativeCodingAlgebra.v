(** Arithmetic used by the internal EA coding constructions.  The carrier of
    the setoid semiring is syntax, with equality given by term denotation in an
    arbitrary EA model.  No representatives of model operations are chosen.
    Every induction is on a displayed formula accepted by [delta0b TEA]. *)
From Stdlib Require Import Setoid Morphisms Ring Ring_theory.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalValueHelpers EANativeInduction EANativeModelLaws EANativeOrder
  EANativeTermAlgebra EANativeTermOrder EANativeAddition EANativeAdditionOrder
  EANativeMultiplication EANativeExponent.
Unset Implicit Arguments.

Section CodingAlgebra.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem ent_mul_associative rho a b c :
  ent_equal M A rho (mul (mul a b) c) (mul a (mul b c)).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (mul (mul (Var 1) (Var 2)) (Var 0))
      (mul (Var 1) (mul (Var 2) (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (mul (mul (Var 0) (Var 1)) zero)
        (mul (Var 0) (mul (Var 1) zero))).
      repeat setoid_rewrite (ent_mul_zero M HM tau). reflexivity.
    - intros tau IH. change (ent_equal M A tau
        (mul (mul (Var 1) (Var 2)) (Var 0))
        (mul (Var 1) (mul (Var 2) (Var 0)))) in IH.
      change (ent_equal M A tau (mul (mul (Var 1) (Var 2)) (succ (Var 0)))
        (mul (Var 1) (mul (Var 2) (succ (Var 0))))).
      setoid_rewrite (ent_mul_successor M HM tau).
      setoid_rewrite (ent_mul_add_right M classic HM tau).
      setoid_rewrite IH. reflexivity. }
  exact (ent_valid_instance3 M A _ H rho c a b).
Qed.

Theorem ent_semiring_theory rho :
  semi_ring_theory zero one add mul (ent_equal M A rho).
Proof.
  constructor.
  - apply ent_zero_add; assumption.
  - apply ent_add_commutative; assumption.
  - intros; symmetry; apply ent_add_associative; assumption.
  - apply ent_one_mul; assumption.
  - apply ent_zero_mul; assumption.
  - apply ent_mul_commutative; assumption.
  - intros; symmetry; apply ent_mul_associative.
  - apply ent_mul_add_left; assumption.
Qed.

Section Polynomial.
Variable rho : er_valuation M.
Add Ring ent_coding_semiring : (ent_semiring_theory rho).

Theorem ent_mul_interchange a b c d :
  ent_equal M A rho (mul (mul a b) (mul c d)) (mul (mul a c) (mul b d)).
Proof. ring. Qed.

Theorem ent_mul_one a : ent_equal M A rho (mul a one) a.
Proof. ring. Qed.
End Polynomial.

Theorem ent_successor_as_add_one rho a : ent_equal M A rho (succ a) (add a one).
Proof.
  unfold one. setoid_rewrite (ent_add_successor M HM rho).
  setoid_rewrite (ent_add_zero M HM rho). reflexivity.
Qed.

Theorem ent_order_total rho a b : ent_order M A rho a b \/ ent_order M A rho b a.
Proof.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy].
  unfold ent_order. rewrite (er_le_values M A rho a b x y Hx Hy),
    (er_le_values M A rho b a y x Hy Hx).
  apply ean_order_total; assumption.
Qed.

Theorem ent_order_antisymmetric rho a b :
  ent_order M A rho a b -> ent_order M A rho b a -> ent_equal M A rho a b.
Proof.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy].
  unfold ent_order, ent_equal. rewrite (er_le_values M A rho a b x y Hx Hy),
    (er_le_values M A rho b a y x Hy Hx), (er_eq_values M A rho a b x y Hx Hy).
  apply ean_order_antisymmetric; assumption.
Qed.

Theorem ent_equal_order rho a b : ent_equal M A rho a b -> ent_order M A rho a b.
Proof. intro E. setoid_rewrite E. apply ent_order_reflexive; assumption. Qed.

Theorem ent_order_zero rho a : ent_order M A rho a zero <-> ent_equal M A rho a zero.
Proof.
  exact (proj1 (er_iff_denote M classic rho _ _)
    (er_base_instances M A (er_model_base M HM) 9 a zero _ eq_refl rho)).
Qed.

Theorem ent_successor_strict rho a : ~ ent_order M A rho (succ a) a.
Proof.
  destruct (er_term_total M A rho a) as [x Hx], (er_unary_total M A 0 x) as [sx Hsx].
  unfold ent_order. rewrite (er_le_values M A rho (succ a) a sx x
    (er_fn1_eval M rho 0 a x sx Hx Hsx) Hx).
  exact (ean_successor_strict M classic HM x sx Hsx).
Qed.

Theorem ent_order_discrete rho a b : ent_order M A rho a b ->
  ent_equal M A rho a b \/ ent_order M A rho (succ a) b.
Proof.
  destruct (er_term_total M A rho a) as [x Hx], (er_term_total M A rho b) as [y Hy],
    (er_unary_total M A 0 x) as [sx Hsx].
  unfold ent_order, ent_equal. rewrite (er_le_values M A rho a b x y Hx Hy),
    (er_eq_values M A rho a b x y Hx Hy),
    (er_le_values M A rho (succ a) b sx y (er_fn1_eval M rho 0 a x sx Hx Hsx) Hy).
  exact (ean_order_discrete M classic HM x y sx Hsx).
Qed.

Theorem ent_strict_order rho a b :
  ~ ent_order M A rho b a <-> ent_order M A rho (succ a) b.
Proof.
  split.
  - intro Hnot. destruct (ent_order_total rho a b) as [Hab|Hba]; [|contradiction].
    destruct (ent_order_discrete rho a b Hab) as [E|H]; [|exact H].
    exfalso. apply Hnot, ent_equal_order. now symmetry.
  - intros H Hba. apply (ent_successor_strict rho a).
    exact (ent_order_transitive M classic HM rho (succ a) b a H Hba).
Qed.

Theorem ent_nonzero_positive rho a :
  ~ ent_equal M A rho a zero <-> ent_order M A rho one a.
Proof. rewrite <- (ent_order_zero rho a). apply ent_strict_order. Qed.

Theorem ent_mul_monotone_left rho a b c : ent_order M A rho a b ->
  ent_order M A rho (mul c a) (mul c b).
Proof.
  setoid_rewrite (ent_mul_commutative M classic HM rho c a).
  setoid_rewrite (ent_mul_commutative M classic HM rho c b).
  apply ent_mul_monotone_right; assumption.
Qed.

Theorem ent_mul_self_lower rho a d : ent_order M A rho one d ->
  ent_order M A rho a (mul a d).
Proof.
  intro H. pose proof (ent_mul_monotone_left rho one d a H) as E.
  setoid_rewrite (ent_mul_one rho a) in E. exact E.
Qed.

Theorem ent_mul_step_lower rho a d : ent_order M A rho one d ->
  ent_order M A rho (succ (mul a d)) (mul (succ a) d).
Proof.
  intro H. setoid_rewrite (ent_successor_mul M classic HM rho a d).
  setoid_rewrite (ent_successor_as_add_one rho (mul a d)).
  exact (proj2 (ent_add_order_left M classic HM rho (mul a d) one d) H).
Qed.

Theorem ent_mul_step_strict rho a d : ent_order M A rho one d ->
  ~ ent_order M A rho (mul (succ a) d) (mul a d).
Proof. intro H. apply (proj2 (ent_strict_order rho (mul a d) (mul (succ a) d))).
  now apply ent_mul_step_lower. Qed.

Theorem ent_mul_order_right rho a b d : ent_order M A rho one d ->
  (ent_order M A rho (mul a d) (mul b d) <-> ent_order M A rho a b).
Proof.
  intro Hd. split; [|apply ent_mul_monotone_right; assumption].
  intro Hab. apply classic. intro Hnot.
  pose proof (proj1 (ent_strict_order rho b a) Hnot) as Hs.
  apply (ent_mul_step_strict rho b d Hd).
  exact (ent_order_transitive M classic HM rho (mul (succ b) d) (mul a d) (mul b d)
    (ent_mul_monotone_right M classic HM rho (succ b) a d Hs) Hab).
Qed.

Theorem ent_mul_order_left rho a b d : ent_order M A rho one d ->
  (ent_order M A rho (mul d a) (mul d b) <-> ent_order M A rho a b).
Proof.
  setoid_rewrite (ent_mul_commutative M classic HM rho d a).
  setoid_rewrite (ent_mul_commutative M classic HM rho d b).
  apply ent_mul_order_right.
Qed.

Theorem ent_mul_cancel_right rho a b d : ent_order M A rho one d ->
  ent_equal M A rho (mul a d) (mul b d) -> ent_equal M A rho a b.
Proof.
  intros Hd E. apply ent_order_antisymmetric.
  - apply (proj1 (ent_mul_order_right rho a b d Hd)), ent_equal_order, E.
  - apply (proj1 (ent_mul_order_right rho b a d Hd)), ent_equal_order. now symmetry.
Qed.

Theorem ent_mul_cancel_left rho a b d : ent_order M A rho one d ->
  ent_equal M A rho (mul d a) (mul d b) -> ent_equal M A rho a b.
Proof.
  setoid_rewrite (ent_mul_commutative M classic HM rho d a).
  setoid_rewrite (ent_mul_commutative M classic HM rho d b).
  apply ent_mul_cancel_right.
Qed.

Theorem ent_mul_strict_right rho a b d : ent_order M A rho one d ->
  (~ ent_order M A rho (mul b d) (mul a d) <-> ~ ent_order M A rho b a).
Proof. intro H. now rewrite (ent_mul_order_right rho b a d H). Qed.

Theorem ent_mul_add_bound rho q r d e :
  ~ ent_order M A rho d r -> ~ ent_order M A rho e q ->
  ~ ent_order M A rho (mul e d) (add (mul q d) r).
Proof.
  intros Hr Hq. apply (proj2 (ent_strict_order rho (add (mul q d) r) (mul e d))).
  apply (ent_order_transitive M classic HM rho _ (mul (succ q) d)).
  - setoid_rewrite (ent_successor_mul M classic HM rho q d).
    setoid_rewrite <- (ent_add_successor M HM rho (mul q d) r).
    apply (proj2 (ent_add_order_left M classic HM rho (mul q d) (succ r) d)).
    exact (proj1 (ent_strict_order rho r d) Hr).
  - apply (ent_mul_monotone_right M classic HM rho (succ q) e d).
    exact (proj1 (ent_strict_order rho q e) Hq).
Qed.

Theorem ent_prepend_bound rho r b c d :
  ~ ent_order M A rho b r -> ~ ent_order M A rho d c ->
  ~ ent_order M A rho (mul b d) (add r (mul b c)).
Proof.
  setoid_rewrite (ent_mul_commutative M classic HM rho b d).
  setoid_rewrite (ent_mul_commutative M classic HM rho b c).
  setoid_rewrite (ent_add_commutative M classic HM rho r (mul c b)).
  apply ent_mul_add_bound.
Qed.

Theorem ent_exp_add rho a b :
  ent_equal M A rho (exp2 (add a b)) (mul (exp2 a) (exp2 b)).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Eq (exp2 (add (Var 1) (Var 0))) (mul (exp2 (Var 1)) (exp2 (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_equal M A tau (exp2 (add (Var 0) zero))
        (mul (exp2 (Var 0)) (exp2 zero))).
      setoid_rewrite (ent_add_zero M HM tau).
      setoid_rewrite (ent_exp_zero M HM tau). symmetry. apply ent_mul_one.
    - intros tau IH. change (ent_equal M A tau (exp2 (add (Var 1) (Var 0)))
        (mul (exp2 (Var 1)) (exp2 (Var 0)))) in IH.
      change (ent_equal M A tau (exp2 (add (Var 1) (succ (Var 0))))
        (mul (exp2 (Var 1)) (exp2 (succ (Var 0))))).
      setoid_rewrite (ent_add_successor M HM tau).
      setoid_rewrite (ent_exp_successor M HM tau).
      setoid_rewrite (ent_mul_add_right M classic HM tau).
      setoid_rewrite IH. reflexivity. }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_exp_step_lower rho a : ent_order M A rho (exp2 a) (exp2 (succ a)).
Proof. setoid_rewrite (ent_exp_successor M HM rho a).
  apply ent_add_lower_left; assumption. Qed.

Theorem ent_exp_monotone rho a b : ent_order M A rho a b ->
  ent_order M A rho (exp2 a) (exp2 b).
Proof.
  assert (H : forall tau, er_formula_denote M tau
    (Imp (le (Var 1) (Var 0)) (le (exp2 (Var 1)) (exp2 (Var 0))))).
  { apply (ent_bounded_induction M classic HM); [reflexivity| |].
    - intro tau. change (ent_order M A tau (Var 0) zero ->
        ent_order M A tau (exp2 (Var 0)) (exp2 zero)).
      intro H. apply (proj1 (ent_order_zero tau (Var 0))) in H.
      setoid_rewrite H. apply ent_order_reflexive; assumption.
    - intros tau IH. change (ent_order M A tau (Var 1) (Var 0) ->
        ent_order M A tau (exp2 (Var 1)) (exp2 (Var 0))) in IH.
      change (ent_order M A tau (Var 1) (succ (Var 0)) ->
        ent_order M A tau (exp2 (Var 1)) (exp2 (succ (Var 0)))).
      intro H. apply (proj1 (ent_order_successor M classic HM tau (Var 1) (Var 0))) in H.
      destruct H as [H|E].
      + exact (ent_order_transitive M classic HM tau (exp2 (Var 1)) (exp2 (Var 0))
          (exp2 (succ (Var 0))) (IH H) (ent_exp_step_lower tau (Var 0))).
      + setoid_rewrite E. apply ent_order_reflexive; assumption. }
  exact (ent_valid_instance2 M A _ H rho b a).
Qed.

Theorem ent_exp_positive rho a : ent_order M A rho one (exp2 a).
Proof.
  apply (ent_order_transitive M classic HM rho one (succ a) (exp2 a)).
  - apply (proj2 (ent_successor_order M classic HM rho zero a)).
    apply ent_zero_le; assumption.
  - apply ent_exp_index_successor; assumption.
Qed.

Theorem ent_exp_strict_step rho a : ~ ent_order M A rho (exp2 (succ a)) (exp2 a).
Proof.
  apply (proj2 (ent_strict_order rho (exp2 a) (exp2 (succ a)))).
  setoid_rewrite (ent_exp_successor M HM rho a).
  setoid_rewrite (ent_successor_as_add_one rho (exp2 a)).
  apply (proj2 (ent_add_order_left M classic HM rho (exp2 a) one (exp2 a))).
  apply ent_exp_positive.
Qed.

Theorem ent_exp_order rho a b :
  ent_order M A rho (exp2 a) (exp2 b) <-> ent_order M A rho a b.
Proof.
  split; [|apply ent_exp_monotone]. intro Hab. apply classic. intro Hnot.
  apply (ent_exp_strict_step rho b).
  apply (ent_order_transitive M classic HM rho (exp2 (succ b)) (exp2 a) (exp2 b));
    [|exact Hab].
  apply ent_exp_monotone, (proj1 (ent_strict_order rho b a)), Hnot.
Qed.

Lemma ean_value_positive rho i : ~ er_zero M (rho i) -> ent_order M A rho one (Var i).
Proof.
  intro H. apply (proj1 (ent_nonzero_positive rho (Var i))). intro E. apply H.
  apply (proj1 (er_equal_term_evaluations M A rho (Var i) zero E (rho i))).
  apply er_var_eval, A.
Qed.

Theorem ean_add_lower_left a b c : er_addition M a b c -> er_order M a c.
Proof.
  intro H. pose (rho := erv_values M a b c c).
  exact (proj1 (er_le_values M A rho (Var 0) (add (Var 0) (Var 1)) a c
    (er_var_eval M A rho 0)
    (er_fn2_eval M rho 0 (Var 0) (Var 1) a b c
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) H))
    (ent_add_lower_left M classic HM rho (Var 0) (Var 1))).
Qed.

Theorem ean_add_lower_right a b c : er_addition M a b c -> er_order M b c.
Proof. intro H. apply (ean_add_lower_left b a c), ean_add_commutative; assumption. Qed.

Theorem ean_add_cancel_right a b d ad bd :
  er_addition M a d ad -> er_addition M b d bd ->
  er_equality M ad bd -> er_equality M a b.
Proof.
  intros Ha Hb E. pose (rho := erv_values M a b d d).
  assert (H : ent_equal M A rho (add (Var 0) (Var 2)) (add (Var 1) (Var 2))).
  { apply (proj2 (er_eq_values M A rho _ _ ad bd
      (er_fn2_eval M rho 0 (Var 0) (Var 2) a d ad
        (er_var_eval M A rho 0) (er_var_eval M A rho 2) Ha)
      (er_fn2_eval M rho 0 (Var 1) (Var 2) b d bd
        (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hb))). exact E. }
  exact (proj1 (er_eq_values M A rho (Var 0) (Var 1) a b
    (er_var_eval M A rho 0) (er_var_eval M A rho 1))
    (ent_add_cancel_right M classic HM rho (Var 0) (Var 1) (Var 2) H)).
Qed.

Theorem ean_add_cancel_left a b d da db :
  er_addition M d a da -> er_addition M d b db ->
  er_equality M da db -> er_equality M a b.
Proof.
  intros Ha Hb E. apply (ean_add_cancel_right a b d da db);
    [now apply ean_add_commutative|now apply ean_add_commutative|exact E].
Qed.

Theorem ean_mul_monotone_right a b d ad bd :
  er_multiplication M a d ad -> er_multiplication M b d bd ->
  er_order M a b -> er_order M ad bd.
Proof.
  intros Ha Hb H. pose (rho := erv_values M a b d d).
  apply (proj1 (er_le_values M A rho (mul (Var 0) (Var 2)) (mul (Var 1) (Var 2)) ad bd
    (er_fn2_eval M rho 1 (Var 0) (Var 2) a d ad
      (er_var_eval M A rho 0) (er_var_eval M A rho 2) Ha)
    (er_fn2_eval M rho 1 (Var 1) (Var 2) b d bd
      (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hb))).
  apply (ent_mul_monotone_right M classic HM rho (Var 0) (Var 1) (Var 2)).
  exact (proj2 (er_le_values M A rho (Var 0) (Var 1) a b
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)) H).
Qed.

Theorem ean_mul_order_right a b d ad bd :
  ~ er_zero M d -> er_multiplication M a d ad -> er_multiplication M b d bd ->
  (er_order M ad bd <-> er_order M a b).
Proof.
  intros Hd Ha Hb. pose (rho := erv_values M a b d d).
  pose proof (ent_mul_order_right rho (Var 0) (Var 1) (Var 2)
    (ean_value_positive rho 2 Hd)) as H.
  unfold ent_order in H.
  rewrite (er_le_values M A rho (mul (Var 0) (Var 2)) (mul (Var 1) (Var 2)) ad bd
    (er_fn2_eval M rho 1 (Var 0) (Var 2) a d ad
      (er_var_eval M A rho 0) (er_var_eval M A rho 2) Ha)
    (er_fn2_eval M rho 1 (Var 1) (Var 2) b d bd
      (er_var_eval M A rho 1) (er_var_eval M A rho 2) Hb)),
    (er_le_values M A rho (Var 0) (Var 1) a b
      (er_var_eval M A rho 0) (er_var_eval M A rho 1)) in H. exact H.
Qed.

Theorem ean_mul_self_lower a d p :
  ~ er_zero M d -> er_multiplication M a d p -> er_order M a p.
Proof.
  intros Hd Hp. pose (rho := erv_values M a d p p).
  exact (proj1 (er_le_values M A rho (Var 0) (mul (Var 0) (Var 1)) a p
    (er_var_eval M A rho 0)
    (er_fn2_eval M rho 1 (Var 0) (Var 1) a d p
      (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hp))
    (ent_mul_self_lower rho (Var 0) (Var 1) (ean_value_positive rho 1 Hd))).
Qed.

Theorem ean_exponent_nonzero a e : er_exponent M a e -> ~ er_zero M e.
Proof.
  intros He Hz. pose (rho := fun _ : nat => a).
  assert (E : ent_equal M A rho (exp2 (Var 0)) zero).
  { exact (er_eq_same_value M A rho (exp2 (Var 0)) zero e
      (er_fn1_eval M rho 1 (Var 0) a e (er_var_eval M A rho 0) He) Hz). }
  pose proof (ent_exp_positive rho (Var 0)) as H.
  setoid_rewrite E in H. exact (ent_successor_strict rho zero H).
Qed.

Theorem ean_exponent_index_successor a sa e :
  er_successor M a sa -> er_exponent M a e -> er_order M sa e.
Proof.
  intros Hs He. pose (rho := fun _ : nat => a).
  exact (proj1 (er_le_values M A rho (succ (Var 0)) (exp2 (Var 0)) sa e
    (er_fn1_eval M rho 0 (Var 0) a sa (er_var_eval M A rho 0) Hs)
    (er_fn1_eval M rho 1 (Var 0) a e (er_var_eval M A rho 0) He))
    (ent_exp_index_successor M classic HM rho (Var 0))).
Qed.

Theorem ean_exponent_monotone a b ea eb : er_exponent M a ea -> er_exponent M b eb ->
  er_order M a b -> er_order M ea eb.
Proof.
  intros Ha Hb H. pose (rho := erv_values M a b ea eb).
  apply (proj1 (er_le_values M A rho (exp2 (Var 0)) (exp2 (Var 1)) ea eb
    (er_fn1_eval M rho 1 (Var 0) a ea (er_var_eval M A rho 0) Ha)
    (er_fn1_eval M rho 1 (Var 1) b eb (er_var_eval M A rho 1) Hb))).
  apply ent_exp_monotone.
  exact (proj2 (er_le_values M A rho (Var 0) (Var 1) a b
    (er_var_eval M A rho 0) (er_var_eval M A rho 1)) H).
Qed.

Theorem ean_exponent_add a b ab ea eb eab : er_addition M a b ab ->
  er_exponent M a ea -> er_exponent M b eb -> er_exponent M ab eab ->
  er_multiplication M ea eb eab.
Proof.
  intros Hab Ha Hb He. pose (rho := erv_values M a b ab ab).
  assert (Hl : er_term_denote M rho (exp2 (add (Var 0) (Var 1))) eab).
  { exact (er_fn1_eval M rho 1 (add (Var 0) (Var 1)) ab eab
      (er_fn2_eval M rho 0 (Var 0) (Var 1) a b ab
        (er_var_eval M A rho 0) (er_var_eval M A rho 1) Hab) He). }
  pose proof (proj1 (er_equal_term_evaluations M A rho _ _
    (ent_exp_add rho (Var 0) (Var 1)) eab) Hl) as Hr.
  exact (proj1 (erv_binary M A rho 1 (exp2 (Var 0)) (exp2 (Var 1)) ea eb eab
    (er_fn1_eval M rho 1 (Var 0) a ea (er_var_eval M A rho 0) Ha)
    (er_fn1_eval M rho 1 (Var 1) b eb (er_var_eval M A rho 1) Hb)) Hr).
Qed.

End CodingAlgebra.

Print Assumptions ent_mul_associative.
Print Assumptions ent_semiring_theory.
Print Assumptions ent_mul_interchange.
Print Assumptions ent_strict_order.
Print Assumptions ent_mul_order_right.
Print Assumptions ent_mul_cancel_right.
Print Assumptions ent_prepend_bound.
Print Assumptions ent_exp_add.
Print Assumptions ent_exp_order.
Print Assumptions ean_add_cancel_right.
Print Assumptions ean_mul_order_right.
Print Assumptions ean_exponent_nonzero.
Print Assumptions ean_exponent_add.
