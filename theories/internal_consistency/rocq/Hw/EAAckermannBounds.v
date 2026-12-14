(** Numeric bounds for Ackermann sets in every model of the original EA.
    A mask is the predecessor of an exponential.  Its bit characterization
    uses one displayed bounded induction formula; no induction on arbitrary
    predicates or finiteness of the model's carrier is assumed. *)
From Stdlib Require Import Lists.List Setoid Morphisms Ring.
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EARelationalValueHelpers EANativeInduction EANativeModelLaws EANativeOrder
  EANativePredecessor EANativeTermAlgebra EANativeTermOrder EANativeAddition
  EANativeMultiplication EANativeCodingAlgebra EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics
  EAAckermannSyntax EAAckermannBits EAAckermannExtensionality
  EAAckermannComprehensionAlgebra EAAckermannComprehension.
Import ListNotations.
Unset Implicit Arguments.

Definition eaa_subset M a b := forall i, eaa_member M i a -> eaa_member M i b.

Definition eaa_mask_predicate :=
  bounded_forall (exp2 (Var 0))
    (Imp (Eq (exp2 (Var 1)) (succ (Var 0)))
      (bounded_forall (Var 1)
        (Imp (Not (le (Var 2) (Var 0)))
          (eaa_member_formula (Var 0) (Var 1))))).

Theorem eaa_mask_predicate_delta0 : delta0b TEA eaa_mask_predicate = true.
Proof. reflexivity. Qed.
Theorem eaa_mask_predicate_scoped : scoped 1 eaa_mask_predicate = true.
Proof. reflexivity. Qed.

Definition eaa_mask_stage M q := forall e m,
  er_exponent M q e -> er_successor M m e ->
  forall i, ~ er_order M q i -> eaa_member M i m.

Section Bounds.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let B := ean_model_base_laws M classic HM.

Section MaskPolynomial.
Variable rho : er_valuation M.
Add Ring eaa_mask_semiring : (ent_semiring_theory M classic HM rho).
Lemma eaa_mask_polynomial a : ent_equal M A rho
  (add (add a one) (add a one))
  (add (add (mul (add one one) a) one) one).
Proof. unfold A. ring. Qed.
End MaskPolynomial.

Theorem eaa_subset_order a b : eaa_subset M a b -> er_order M a b.
Proof.
  intro H. pose (rho := enc_values M [a]).
  destruct (eaa_subset_comprehension M classic HM
    (eaa_member_formula (Var 0) (Var 1)) rho b eq_refl) as [c [Hcb Hc]].
  assert (E : er_equality M a c).
  { apply (eaa_extensionality M classic HM). intro i.
    rewrite (Hc i), (eaa_member_denote M classic HM (er_extend M i rho)
      (Var 0) (Var 1) i a ltac:(enc_eval A) ltac:(enc_eval A)).
    specialize (H i). tauto. }
  exact (proj2 (er_order_proper M A a c b b E (er_eq_refl M A b)) Hcb).
Qed.

Theorem eaa_member_exponent_bound i a e :
  er_exponent M i e -> eaa_member M i a -> er_order M e a.
Proof.
  intros He [o [Ho [k [q [Hk [_ [Hshift Hlow]]]]]]].
  pose (rho := enc_values M [i]).
  assert (Eik : er_equality M i k).
  { exact (proj1 (er_equal_term_evaluations M A rho (mul one (Var 0)) (Var 0)
      (ent_one_mul M classic HM rho (Var 0)) k)
      (er_fn2_eval M rho 1 one (Var 0) o i k (eaa_one_eval M rho o Ho)
        (er_var_eval M A rho 0) Hk)). }
  assert (Hqnonzero : ~ er_zero M q).
  { intro Hqz. apply (eaa_one_nonzero M classic HM o Ho).
    pose proof (proj1 (erb_order_zero M B o q Hqz)
      (ean_low_bound M classic HM q o o Hlow)) as Eoq.
    exact (proj2 (er_zero_proper M A o q Eoq) Hqz). }
  destruct Hshift as [t [Ht [p [sq [np [Hp [_ [_ [Hpa _]]]]]]]]].
  assert (Hit : er_exponent M i t).
  { exact (proj2 (er_unary_proper M A 1 i k t t Eik (er_eq_refl M A t)) Ht). }
  assert (Hta : er_order M t a).
  { apply (ean_order_transitive M classic HM t p a); [|exact Hpa].
    apply (ean_mul_self_lower M classic HM t q p Hqnonzero).
    exact (enf_mul_comm M classic HM q t p Hp). }
  exact (proj2 (er_order_proper M A e t a a
    (er_unary_unique M A 1 i e t He Hit) (er_eq_refl M A a)) Hta).
Qed.

Theorem eaa_member_below_exponent i a q e :
  er_exponent M q e -> ~ er_order M e a ->
  eaa_member M i a -> ~ er_order M q i.
Proof.
  intros He Ha Hi Hqi. destruct (er_unary_total M A 1 i) as [ei Hei].
  apply Ha. exact (ean_order_transitive M classic HM e ei a
    (ean_exponent_monotone M classic HM q i e ei He Hei Hqi)
    (eaa_member_exponent_bound i a ei Hei Hi)).
Qed.

Theorem eaa_mask_predicate_denote rho q :
  er_formula_denote M (er_extend M q rho) eaa_mask_predicate <-> eaa_mask_stage M q.
Proof.
  destruct (er_unary_total M A 1 q) as [e He].
  unfold eaa_mask_predicate.
  rewrite (enc_bounded_forall_denote M A (er_extend M q rho)
    (exp2 (Var 0)) _ e ltac:(enc_eval A)).
  assert (E : forall m, er_formula_denote M (er_extend M m (er_extend M q rho))
    (Imp (Eq (exp2 (Var 1)) (succ (Var 0)))
      (bounded_forall (Var 1) (Imp (Not (le (Var 2) (Var 0)))
        (eaa_member_formula (Var 0) (Var 1))))) <->
    (er_successor M m e -> forall i, er_order M i q ->
      ~ er_order M q i -> eaa_member M i m)).
  { intro m. change ((er_formula_denote M (er_extend M m (er_extend M q rho))
        (Eq (exp2 (Var 1)) (succ (Var 0))) ->
      er_formula_denote M (er_extend M m (er_extend M q rho))
        (bounded_forall (Var 1) (Imp (Not (le (Var 2) (Var 0)))
          (eaa_member_formula (Var 0) (Var 1))))) <->
      (er_successor M m e -> forall i, er_order M i q ->
        ~ er_order M q i -> eaa_member M i m)).
    rewrite (enc_eq_value M A (er_extend M m (er_extend M q rho))
      (exp2 (Var 1)) (succ (Var 0)) e ltac:(enc_eval A)),
      (erv_unary_variable M A _ 0 0 e),
      (enc_bounded_forall_denote M A (er_extend M m (er_extend M q rho))
        (Var 1) _ q ltac:(enc_eval A)).
    assert (F : forall i, er_formula_denote M
      (er_extend M i (er_extend M m (er_extend M q rho)))
      (Imp (Not (le (Var 2) (Var 0))) (eaa_member_formula (Var 0) (Var 1))) <->
      (~ er_order M q i -> eaa_member M i m)).
    { intro i. change ((~ er_formula_denote M
        (er_extend M i (er_extend M m (er_extend M q rho))) (le (Var 2) (Var 0)) ->
        er_formula_denote M (er_extend M i (er_extend M m (er_extend M q rho)))
          (eaa_member_formula (Var 0) (Var 1))) <->
        (~ er_order M q i -> eaa_member M i m)).
      rewrite (ean_le_variables M A), (eaa_member_denote M classic HM
        (er_extend M i (er_extend M m (er_extend M q rho)))
        (Var 0) (Var 1) i m ltac:(enc_eval A) ltac:(enc_eval A)). reflexivity. }
    setoid_rewrite F. reflexivity. }
  setoid_rewrite E. unfold eaa_mask_stage. split.
  - intros H e' m He' Hm i Hi.
    pose proof (er_unary_unique M A 1 q e' e He' He) as Eee.
    assert (Hme : er_successor M m e).
    { exact (er_unary_output M A 0 m e' e Eee Hm). }
    apply (H m (ean_successor_le M classic HM m e Hme) Hme i); [|exact Hi].
    destruct (ean_order_total M classic HM i q); tauto.
  - intros H m Hm Hme i Hi Hqi. exact (H e m He Hme i Hqi).
Qed.

Lemma eaa_mask_prepend q sq e a E m o :
  er_successor M q sq -> er_exponent M q e -> er_successor M a e ->
  er_exponent M sq E -> er_successor M m E -> eaa_one M o ->
  ean_prepend M a o o m.
Proof.
  intros Hq He Ha HE Hm Ho.
  destruct (ean_prepend_total M HM a o o) as [b Hb].
  pose (rho := enc_values M [a;q]).
  assert (Eexp : ent_equal M A rho (exp2 (Var 1)) (succ (Var 0))).
  { exact (er_eq_same_value M A rho (exp2 (Var 1)) (succ (Var 0)) e
      ltac:(enc_eval A) ltac:(enc_eval A)). }
  assert (Ep : ent_equal M A rho (exp2 (succ (Var 1)))
    (succ (add (mul (exp2 one) (Var 0)) one))).
  { setoid_rewrite (ent_exp_successor M HM rho (Var 1)).
    setoid_rewrite Eexp. setoid_rewrite (eaa_exp_one M HM rho).
    setoid_rewrite (ent_successor_as_add_one M HM rho (Var 0)).
    setoid_rewrite (ent_successor_as_add_one M HM rho one).
    setoid_rewrite (ent_successor_as_add_one M HM rho
      (add (mul (add one one) (Var 0)) one)).
    apply eaa_mask_polynomial. }
  assert (HbE : er_successor M b E).
  { apply (proj1 (erv_unary M A rho 0
      (add (mul (exp2 one) (Var 0)) one) b E
      (eaa_prepend_eval M rho (Var 0) one one a o o b
        ltac:(enc_eval A) (eaa_one_eval M rho o Ho)
        (eaa_one_eval M rho o Ho) Hb))).
    exact (proj1 (er_equal_term_evaluations M A rho _ _ Ep E) ltac:(enc_eval A)). }
  pose proof (proj1 (ean_successor_equality M classic HM b m E E HbE Hm)
    (er_eq_refl M A E)) as Ebm.
  destruct Hb as [t [p [Ht [Hp Hpb]]]]. exists t,p. split; [exact Ht|].
  split; [exact Hp|]. exact (er_binary_output M A 0 p o b m Ebm Hpb).
Qed.

Theorem eaa_mask_members_below q : eaa_mask_stage M q.
Proof.
  apply (ean_definable_induction M classic HM (eaa_mask_stage M)).
  - exists eaa_mask_predicate, (enc_values M []). split.
    + exact eaa_mask_predicate_delta0.
    + apply eaa_mask_predicate_denote.
  - intros z Hz e m He Hm i Hi. exfalso. exact (Hi (ean_zero_le M classic HM z i Hz)).
  - intros x sx Hsx IH E m HE Hm i Hi.
    destruct (er_unary_total M A 1 x) as [e He].
    destruct (ean_predecessor M classic HM e
      (ean_exponent_nonzero M classic HM x e He)) as [a Ha].
    destruct (eaa_one_total M HM) as [o Ho].
    pose proof (eaa_mask_prepend x sx e a E m o Hsx He Ha HE Hm Ho) as Hp.
    destruct (ean_predecessor_cases M classic HM i) as [Hiz|[j [_ Hji]]].
    + apply (proj2 (eaa_member_one M classic HM i m o Ho)).
      exact (ean_prepend_first M classic HM a o o m i Hiz
        (eaa_one_fits M classic HM o Ho) Hp).
    + rewrite <- (eaa_member_shift M classic HM m a o j i Ho Hji
        (proj1 (ean_prepend_split M classic HM a o o m
          (eaa_one_fits M classic HM o Ho) Hp))).
      apply (IH e a He Ha j). intro Hxj. apply Hi.
      exact (proj1 (ean_successor_order M classic HM x j sx i Hsx Hji) Hxj).
Qed.

Theorem eaa_mask_members q e m : er_exponent M q e -> er_successor M m e ->
  forall i, eaa_member M i m <-> ~ er_order M q i.
Proof.
  intros He Hm i. split.
  - exact (eaa_member_below_exponent i m q e He (ean_successor_strict M classic HM m e Hm)).
  - exact (eaa_mask_members_below q e m He Hm i).
Qed.

Theorem eaa_members_below_iff a q e : er_exponent M q e ->
  ((forall i, eaa_member M i a -> ~ er_order M q i) <-> ~ er_order M e a).
Proof.
  intro He. split.
  - intro H. destruct (ean_predecessor M classic HM e
      (ean_exponent_nonzero M classic HM q e He)) as [m Hm].
    assert (Ham : er_order M a m).
    { apply eaa_subset_order. intros i Hi.
      apply (proj2 (eaa_mask_members q e m He Hm i)), H, Hi. }
    intro Hea. exact (ean_successor_strict M classic HM m e Hm
      (ean_order_transitive M classic HM e a m Hea Ham)).
  - intros Ha i Hi. exact (eaa_member_below_exponent i a q e He Ha Hi).
Qed.

Theorem eaa_high_member a q e : er_exponent M q e -> er_order M e a ->
  exists i, eaa_member M i a /\ er_order M q i.
Proof.
  intros He Hea. apply classic. intro Hnone.
  apply (proj1 (eaa_members_below_iff a q e He)); [|exact Hea].
  intros i Hi Hqi. apply Hnone. exists i. auto.
Qed.

End Bounds.

Print Assumptions eaa_subset_order.
Print Assumptions eaa_member_exponent_bound.
Print Assumptions eaa_mask_predicate_denote.
Print Assumptions eaa_mask_members.
Print Assumptions eaa_members_below_iff.
Print Assumptions eaa_high_member.
