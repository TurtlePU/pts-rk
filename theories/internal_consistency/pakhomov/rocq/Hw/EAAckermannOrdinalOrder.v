(** Order and membership inside one native ordinal trace.  Both reverse
    inductions use displayed Delta0 predicates; no external index decoding
    or induction over arbitrary predicates is used. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas
  EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
  EANativeInduction EANativeModelLaws EANativeOrder EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeRecoding EANativeEvalTactics
  EABoundedReverseInduction EAAckermannSyntax EAAckermannBits
  EAAckermannNumerals EAAckermannOrdinalSemantics.
Unset Implicit Arguments.

Definition eao_field_comparison M c w j y i := forall x,
  ean_field M c w i x -> er_order M i j ->
  er_order M y x /\ (~er_order M j i -> ~er_order M x y).
Definition eao_field_comparison_formula := bounded_forall (Var 1)
  (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
    (Imp (le (Var 1) (Var 4))
      (And (le (Var 5) (Var 0))
        (Imp (Not (le (Var 4) (Var 1))) (Not (le (Var 0) (Var 5))))))).
Definition eao_field_membership M c w j y i := forall x,
  ean_field M c w i x -> (eaa_member M y x <-> ~er_order M j i).
Definition eao_field_membership_formula := bounded_forall (Var 1)
  (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
    (Iff (eaa_member_formula (Var 5) (Var 0)) (Not (le (Var 4) (Var 1))))).

Lemma eao_field_comparison_delta0 : delta0b TEA eao_field_comparison_formula = true.
Proof. reflexivity. Qed.
Lemma eao_field_membership_delta0 : delta0b TEA eao_field_membership_formula = true.
Proof. reflexivity. Qed.

Section OrdinalOrder.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma eao_set_successor_strict a b : eaa_set_successor M a b -> ~er_order M b a.
Proof.
  intro H. destruct (er_unary_total M A 0 a) as [sa Hsa].
  intro Hba. apply (ean_successor_strict M classic HM a sa Hsa).
  exact (ean_order_transitive M classic HM sa b a
    (eaa_member_successor_bound M classic HM a sa b Hsa
      (eaa_set_successor_member M HM a b H)) Hba).
Qed.

Lemma eao_field_comparison_denote rho c w j y i :
  er_formula_denote M (er_extend M i (er_extend M c (er_extend M w
    (er_extend M j (er_extend M y rho))))) eao_field_comparison_formula <->
  eao_field_comparison M c w j y i.
Proof.
  pose (tau := er_extend M i (er_extend M c (er_extend M w
    (er_extend M j (er_extend M y rho))))). fold tau.
  unfold eao_field_comparison_formula.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c ltac:(enc_eval A)).
  assert (E : forall x, er_formula_denote M (er_extend M x tau)
      (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
        (Imp (le (Var 1) (Var 4))
          (And (le (Var 5) (Var 0))
            (Imp (Not (le (Var 4) (Var 1))) (Not (le (Var 0) (Var 5))))))) <->
      (ean_field M c w i x -> er_order M i j ->
        er_order M y x /\ (~er_order M j i -> ~er_order M x y))).
  { intro x. change ((er_formula_denote M (er_extend M x tau)
        (field_formula (Var 2) (Var 3) (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M x tau) (le (Var 1) (Var 4)) ->
      er_formula_denote M (er_extend M x tau)
        (And (le (Var 5) (Var 0))
          (Imp (Not (le (Var 4) (Var 1))) (Not (le (Var 0) (Var 5)))))) <->
      (ean_field M c w i x -> er_order M i j ->
        er_order M y x /\ (~er_order M j i -> ~er_order M x y))).
    rewrite (ean_field_denote M classic A (er_extend M x tau)
      (Var 2) (Var 3) (Var 1) (Var 0) c w i x
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (er_and_denote M classic), !ean_le_variables by exact A.
    change ((ean_field M c w i x -> er_order M i j -> er_order M y x /\
      (~er_formula_denote M (er_extend M x tau) (le (Var 4) (Var 1)) ->
       ~er_formula_denote M (er_extend M x tau) (le (Var 0) (Var 5)))) <->
      (ean_field M c w i x -> er_order M i j ->
        er_order M y x /\ (~er_order M j i -> ~er_order M x y))).
    rewrite !ean_le_variables by exact A. reflexivity. }
  setoid_rewrite E. split.
  - intros H x Hx. exact (H x (ean_field_bound M classic HM c w i x Hx) Hx).
  - intros H x _ Hx. exact (H x Hx).
Qed.

Lemma eao_field_comparison_definable c w j y :
  ean_bounded_definable M (eao_field_comparison M c w j y).
Proof.
  exists eao_field_comparison_formula,
    (er_extend M c (er_extend M w (er_extend M j (er_extend M y (fun _ => er_default M))))).
  split; [exact eao_field_comparison_delta0|]. apply eao_field_comparison_denote.
Qed.

Theorem eao_trace_field_comparison c w n B : eao_trace M c w n B ->
  forall j y, er_order M j n -> ean_field M c w j y ->
  forall i, er_order M i n -> eao_field_comparison M c w j y i.
Proof.
  intros (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges) j y Hjn Hy.
  apply (ean_bounded_reverse_induction M classic HM (eao_field_comparison M c w j y) n).
  - apply eao_field_comparison_definable.
  - intros x Hx Hnj. assert (E : er_equality M x y).
    { apply (ean_field_unique M classic HM c w n x y Hx).
      exact (enc_field_index M classic HM c w j n y
        (ean_order_antisymmetric M classic HM j n Hjn Hnj) Hy). }
    split.
    + exact (proj2 (er_order_proper M A y y x y (er_eq_refl M A y) E)
        (ean_order_reflexive M classic HM y)).
    + intros H _. exact (H Hjn).
  - intros i si Hin Hsi Hsin IH x Hx Hij.
    destruct (ean_order_discrete M classic HM i j si Hsi Hij) as [E|Hsij].
    + assert (Ex : er_equality M x y).
      { apply (ean_field_unique M classic HM c w j x y); [|exact Hy].
        exact (enc_field_index M classic HM c w i j x E Hx). }
      split.
      * exact (proj2 (er_order_proper M A y y x y (er_eq_refl M A y) Ex)
          (ean_order_reflexive M classic HM y)).
      * intros H _. apply H. exact (proj2 (er_order_proper M A j j i j
          (er_eq_refl M A j) E) (ean_order_reflexive M classic HM j)).
    + destruct (Hedges i si Hin Hsi Hsin) as (u & v & Hu & Hv & Hfu & Hfv & Hsucc).
      pose proof (proj1 (IH u Hfu Hsij)) as Hyu.
      assert (Ex : er_equality M x v) by exact (ean_field_unique M classic HM c w i x v Hx Hfv).
      split.
      * apply (proj2 (er_order_proper M A y y x v (er_eq_refl M A y) Ex)).
        exact (ean_order_transitive M classic HM y u v Hyu
          (eaa_member_index_bound M classic HM u v (eaa_set_successor_member M HM u v Hsucc))).
      * intros _ Hxy. apply (eao_set_successor_strict u v Hsucc).
        apply (ean_order_transitive M classic HM v y u); [|exact Hyu].
        exact (proj1 (er_order_proper M A x v y y Ex (er_eq_refl M A y)) Hxy).
Qed.

Theorem eao_trace_field_order c w n B i j x y : eao_trace M c w n B ->
  er_order M i n -> er_order M j n -> ean_field M c w i x -> ean_field M c w j y ->
  (er_order M i j <-> er_order M y x).
Proof.
  intros Htrace Hin Hjn Hx Hy. split.
  - intro H. exact (proj1 (eao_trace_field_comparison c w n B Htrace j y Hjn Hy i Hin x Hx H)).
  - intro Hyx. apply classic. intro Hnot.
    destruct (ean_order_total M classic HM i j) as [H|Hji]; [exact (Hnot H)|].
    exact (proj2 (eao_trace_field_comparison c w n B Htrace i x Hin Hx j Hjn y Hy Hji) Hnot Hyx).
Qed.

Theorem eao_trace_field_equal c w n B i j x y : eao_trace M c w n B ->
  er_order M i n -> er_order M j n -> ean_field M c w i x -> ean_field M c w j y ->
  (er_equality M i j <-> er_equality M x y).
Proof.
  intros Htrace Hin Hjn Hx Hy. split.
  - intro E. apply (ean_field_unique M classic HM c w j x y); [|exact Hy].
    exact (enc_field_index M classic HM c w i j x E Hx).
  - intro E. apply (ean_order_antisymmetric M classic HM i j).
    + apply (proj2 (eao_trace_field_order c w n B i j x y Htrace Hin Hjn Hx Hy)).
      exact (proj2 (er_order_proper M A y y x y (er_eq_refl M A y) E)
        (ean_order_reflexive M classic HM y)).
    + apply (proj2 (eao_trace_field_order c w n B j i y x Htrace Hjn Hin Hy Hx)).
      exact (proj2 (er_order_proper M A x y y y E (er_eq_refl M A y))
        (ean_order_reflexive M classic HM y)).
Qed.

Lemma eao_field_membership_denote rho c w j y i :
  er_formula_denote M (er_extend M i (er_extend M c (er_extend M w
    (er_extend M j (er_extend M y rho))))) eao_field_membership_formula <->
  eao_field_membership M c w j y i.
Proof.
  pose (tau := er_extend M i (er_extend M c (er_extend M w
    (er_extend M j (er_extend M y rho))))). fold tau.
  unfold eao_field_membership_formula.
  rewrite (enc_bounded_forall_denote M A tau (Var 1) _ c ltac:(enc_eval A)).
  assert (E : forall x, er_formula_denote M (er_extend M x tau)
      (Imp (field_formula (Var 2) (Var 3) (Var 1) (Var 0))
        (Iff (eaa_member_formula (Var 5) (Var 0)) (Not (le (Var 4) (Var 1))))) <->
      (ean_field M c w i x -> (eaa_member M y x <-> ~er_order M j i))).
  { intro x. change ((er_formula_denote M (er_extend M x tau)
      (field_formula (Var 2) (Var 3) (Var 1) (Var 0)) ->
      er_formula_denote M (er_extend M x tau)
        (Iff (eaa_member_formula (Var 5) (Var 0)) (Not (le (Var 4) (Var 1))))) <->
      (ean_field M c w i x -> (eaa_member M y x <-> ~er_order M j i))).
    rewrite (ean_field_denote M classic A (er_extend M x tau)
      (Var 2) (Var 3) (Var 1) (Var 0) c w i x
      ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
      (er_iff_denote M classic), (eaa_member_denote M classic HM (er_extend M x tau)
      (Var 5) (Var 0) y x ltac:(enc_eval A) ltac:(enc_eval A)).
    change ((ean_field M c w i x -> (eaa_member M y x <->
      ~er_formula_denote M (er_extend M x tau) (le (Var 4) (Var 1)))) <->
      (ean_field M c w i x -> (eaa_member M y x <-> ~er_order M j i))).
    rewrite (ean_le_variables M A). reflexivity. }
  setoid_rewrite E. split.
  - intros H x Hx. exact (H x (ean_field_bound M classic HM c w i x Hx) Hx).
  - intros H x _ Hx. exact (H x Hx).
Qed.

Lemma eao_field_membership_definable c w j y :
  ean_bounded_definable M (eao_field_membership M c w j y).
Proof.
  exists eao_field_membership_formula,
    (er_extend M c (er_extend M w (er_extend M j (er_extend M y (fun _ => er_default M))))).
  split; [exact eao_field_membership_delta0|]. apply eao_field_membership_denote.
Qed.

Theorem eao_trace_field_member c w n B i j x y : eao_trace M c w n B ->
  er_order M i n -> er_order M j n -> ean_field M c w i x -> ean_field M c w j y ->
  (eaa_member M y x <-> ~er_order M j i).
Proof.
  intros Htrace Hin Hjn Hx Hy.
  assert (H : forall i, er_order M i n -> eao_field_membership M c w j y i).
  { destruct Htrace as (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges).
    assert (Htrace : eao_trace M c w n B).
    { exists z,sn. exact (conj Hz (conj Hsn (conj Hcap (conj Hlast (conj Hhead Hedges))))). }
    apply (ean_bounded_reverse_induction M classic HM (eao_field_membership M c w j y) n).
    - apply eao_field_membership_definable.
    - intros v Hv. assert (Ev : er_equality M v z) by exact (ean_field_unique M classic HM c w n v z Hv Hlast).
      split.
      + intro Hmem. exfalso. apply (eaa_member_zero M classic HM y z Hz).
        exact (proj1 (eaa_member_proper M classic HM y y v z (er_eq_refl M A y) Ev) Hmem).
      + intro Hnot. contradiction.
    - intros a sa Han Hsa Hsan IH v Hv.
      destruct (Hedges a sa Han Hsa Hsan) as (u & t & Hu & Ht & Hfu & Hft & Hsucc).
      assert (Ev : er_equality M v t) by exact (ean_field_unique M classic HM c w a v t Hv Hft).
      rewrite (eaa_member_proper M classic HM y y v t (er_eq_refl M A y) Ev),
        (Hsucc y), (IH u Hfu), <- (eao_trace_field_equal c w n B j sa y u Htrace Hjn Hsan Hy Hfu).
      split.
      + intros [E|Hnot] Hja.
        * apply (ean_successor_strict M classic HM a sa Hsa).
          exact (proj1 (er_order_proper M A j sa a a E (er_eq_refl M A a)) Hja).
        * apply Hnot. exact (ean_order_transitive M classic HM j a sa Hja
            (ean_successor_le M classic HM a sa Hsa)).
      + intro Hja. apply classic. intro Hnot.
        apply Hja. apply classic. intro Hjanot.
        assert (Hjsa : er_order M j sa).
        { apply classic. intro Hjnot. apply Hnot. now right. }
        destruct (proj1 (erb_order_successor M Base j a sa Hsa) Hjsa) as [H|E];
          [exact (Hjanot H)|apply Hnot; now left]. }
  exact (H i Hin x Hx).
Qed.

End OrdinalOrder.

Print Assumptions eao_field_comparison_delta0.
Print Assumptions eao_trace_field_order.
Print Assumptions eao_trace_field_equal.
Print Assumptions eao_trace_field_member.
