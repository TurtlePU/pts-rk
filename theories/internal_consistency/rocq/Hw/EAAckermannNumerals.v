(** Individual finite ordinal witnesses inside the actual bounded tower.
    The external natural number indexes the original H numeral schema; all
    arithmetic indices, codes and tower fields live in the arbitrary EA model. *)
From Stdlib Require Import Lists.List.
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder EANativePredecessor
  EANativeAddition EANativeDivision EANativeCodingAlgebra EANativeCodingSyntax
  EANativeFieldSemantics EANativeFields EANativeEvalTactics EANativeTowerSemantics
  EAAckermannSyntax EAAckermannBits EAAckermannComprehensionAlgebra
  EAAckermannComprehension EAAckermannBounds EAAckermannHierarchyTrace.
Import ListNotations.
Unset Implicit Arguments.

Definition eaa_set_successor M a b := forall i,
  eaa_member M i b <-> er_equality M i a \/ eaa_member M i a.
Fixpoint eaa_numeral M (k : nat) (a : er_carrier M) : Prop :=
  match k with
  | 0 => forall i, ~eaa_member M i a
  | S j => exists b, eaa_numeral M j b /\ eaa_set_successor M b a
  end.
Fixpoint eaa_index_value M (k : nat) (a : er_carrier M) : Prop :=
  match k with
  | 0 => er_zero M a
  | S j => exists b, eaa_index_value M j b /\ er_successor M b a
  end.
Fixpoint eaa_index_span M (k : nat) (a b : er_carrier M) : Prop :=
  match k with
  | 0 => er_equality M a b
  | S j => exists sa, er_successor M a sa /\ eaa_index_span M j sa b
  end.

Section Numerals.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Theorem eaa_set_successor_bounded a q e : ~er_order M q a -> er_exponent M q e ->
  exists b, ~er_order M e b /\ eaa_set_successor M a b.
Proof.
  intros Hqa He. destruct (ean_predecessor M classic HM e
    (ean_exponent_nonzero M classic HM q e He)) as [m Hm].
  pose (rho := enc_values M [a]).
  destruct (eaa_subset_comprehension M classic HM
    (Or (Eq (Var 0) (Var 1)) (eaa_member_formula (Var 0) (Var 1))) rho m eq_refl)
    as [b [Hb H]]. exists b. split.
  - intro Heb. exact (ean_successor_strict M classic HM m e Hm
      (ean_order_transitive M classic HM e b m Heb Hb)).
  - intro i. rewrite (H i), (er_or_denote M classic), (ean_eq_variables M A),
      (eaa_member_denote M classic HM (er_extend M i rho) (Var 0) (Var 1) i a
        ltac:(enc_eval A) ltac:(enc_eval A)).
    change ((eaa_member M i m /\ (er_equality M i a \/ eaa_member M i a)) <->
      er_equality M i a \/ eaa_member M i a).
    split; [tauto|]. intro Hi. split; [|exact Hi].
    apply (proj2 (eaa_mask_members M classic HM q e m He Hm i)). intro Hqi.
    destruct Hi as [Ei|Hi].
    + apply Hqa. exact (proj1 (er_order_proper M A q q i a (er_eq_refl M A q) Ei) Hqi).
    + apply Hqa. exact (ean_order_transitive M classic HM q i a Hqi
        (eaa_member_index_bound M classic HM i a Hi)).
Qed.

Theorem eaa_set_successor_member a b : eaa_set_successor M a b -> eaa_member M a b.
Proof. intro H. apply (proj2 (H a)). left. apply er_eq_refl, A. Qed.

Theorem eaa_index_value_total k : exists a, eaa_index_value M k a.
Proof.
  induction k; [apply er_zero_total, A|]. destruct IHk as [a Ha].
  destruct (er_unary_total M A 0 a) as [sa Hsa]. exists sa,a. auto.
Qed.

Theorem eaa_index_span_order k a b : eaa_index_span M k a b -> er_order M a b.
Proof.
  revert a b. induction k; intros a b H.
  - exact (proj1 (er_order_proper M A a a a b (er_eq_refl M A a) H)
      (ean_order_reflexive M classic HM a)).
  - destruct H as [sa [Hsa H]]. exact (ean_order_transitive M classic HM a sa b
      (ean_successor_le M classic HM a sa Hsa) (IHk sa b H)).
Qed.

Theorem eaa_index_span_add k d i n : eaa_index_value M k d ->
  er_addition M i d n -> eaa_index_span M k i n.
Proof.
  revert d i n. induction k; intros d i n Hd Hsum.
  - exact (er_eq_sym M A n i (proj1 (er_add_zero_iff M A Base i d n Hd) Hsum)).
  - destruct Hd as [p [Hp Hpd]]. destruct (er_unary_total M A 0 i) as [si Hsi].
    exists si. split; [exact Hsi|]. apply (IHk p si n Hp).
    exact (proj2 (eaa_add_shift M classic HM i si p d n Hsi Hpd) Hsum).
Qed.

Theorem eaa_index_span_below k d n : eaa_index_value M k d -> er_order M d n ->
  exists i, eaa_index_span M k i n.
Proof.
  intros Hd Hdn. destruct (ean_add_interval M classic HM d n Hdn) as [i Hi].
  exists i. apply (eaa_index_span_add k d i n Hd).
  exact (ean_add_commutative M classic HM d i n Hi).
Qed.

Lemma eaa_trace_edge_values c w n B i si q D : ent_tower_edges M c w n B ->
  er_order M i n -> er_successor M i si -> er_order M si n ->
  ean_field M c w i D -> ean_field M c w si q -> er_exponent M q D.
Proof.
  intros Hedges Hi Hsi Hsin HD Hq.
  destruct (Hedges i si Hi Hsi Hsin) as [u [v [_ [_ [Hu [Hv Huv]]]]]].
  exact (proj1 (er_unary_proper M A 1 u q v D
    (ean_field_unique M classic HM c w si u q Hu Hq)
    (ean_field_unique M classic HM c w i v D Hv HD)) Huv).
Qed.

Theorem eaa_numeral_below_trace k c w n B i D : ent_tower_trace M c w n B ->
  ean_field M c w i D -> eaa_index_span M (S k) i n ->
  exists a, eah_domain M D a /\ eaa_numeral M k a.
Proof.
  revert i D. induction k; intros i D Htrace HD Hspan;
    destruct Hspan as [si [Hsi Hspan]];
    destruct Htrace as [z [sn [Hz [Hsn [Hcap [Hinit [Hhead Hedges]]]]]]].
  - destruct (ean_field_total M classic HM c w si) as [q [_ Hq]].
    assert (Hsin : er_order M si n) by (exact (eaa_index_span_order 0 si n Hspan)).
    assert (Hin : er_order M i n) by (exact (ean_order_transitive M classic HM i si n
      (ean_successor_le M classic HM i si Hsi) Hsin)).
    pose proof (eaa_trace_edge_values c w n B i si q D Hedges Hin Hsi Hsin HD Hq) as Hexp.
    exists z. split.
    + intro HDz. apply (ean_exponent_nonzero M classic HM q D Hexp).
      exact (proj2 (er_zero_proper M A D z (proj1 (erb_order_zero M Base D z Hz) HDz)) Hz).
    + intro j. exact (eaa_member_zero M classic HM j z Hz).
  - destruct (ean_field_total M classic HM c w si) as [q [_ Hq]].
    assert (Htrace : ent_tower_trace M c w n B).
    { exists z,sn. repeat split; assumption. }
    destruct (IHk si q Htrace Hq Hspan) as [a [Ha Hanum]].
    assert (Hsin : er_order M si n) by (exact (eaa_index_span_order (S k) si n Hspan)).
    assert (Hin : er_order M i n) by (exact (ean_order_transitive M classic HM i si n
      (ean_successor_le M classic HM i si Hsi) Hsin)).
    destruct (eaa_set_successor_bounded a q D Ha
      (eaa_trace_edge_values c w n B i si q D Hedges Hin Hsi Hsin HD Hq)) as [b [Hb Hsucc]].
    exists b. split; [exact Hb|]. exists a. auto.
Qed.

Theorem eaa_numeral_below_tower k c w n B z D h : er_zero M z ->
  ean_field M c w z D -> ent_tower_trace M c w n B ->
  eaa_index_value M (S k) h -> er_order M h n ->
  exists a, eah_domain M D a /\ eaa_numeral M k a.
Proof.
  intros Hz HD Htrace Hh Hhn.
  destruct (eaa_index_span_below (S k) h n Hh Hhn) as [i Hi].
  destruct (ean_field_total M classic HM c w i) as [d [_ Hd]].
  destruct (eaa_numeral_below_trace k c w n B i d Htrace Hd Hi) as [a [Ha Hnum]].
  exists a. split; [|exact Hnum]. intro HDa. apply Ha.
  apply (ean_order_transitive M classic HM d D a); [|exact HDa].
  destruct Htrace as [zz [sn [_ [_ [_ [_ [_ Hedges]]]]]]].
  exact (eah_fields_monotone M classic HM c w n B z D HD Hedges i d
    (eaa_index_span_order (S k) i n Hi) (ean_zero_le M classic HM z i Hz) Hd).
Qed.

Theorem eaa_zero_below_tower c w n B z D : er_zero M z -> ean_field M c w z D ->
  ent_tower_trace M c w n B -> ~er_zero M n -> eah_domain M D z.
Proof.
  intros Hz HD [zz [sn [Hzz [Hsn [Hcap [Hinit [Hhead Hedges]]]]]]] Hnz.
  destruct (er_unary_total M A 0 z) as [o Ho].
  pose proof (ean_zero_le M classic HM z n Hz) as Hzn.
  assert (Hon : er_order M o n).
  { destruct (ean_order_discrete M classic HM z n o Ho Hzn) as [E|H]; [|exact H].
    exfalso. apply Hnz. exact (proj1 (er_zero_proper M A z n E) Hz). }
  destruct (ean_field_total M classic HM c w o) as [q [_ Hq]].
  pose proof (eaa_trace_edge_values c w n B z o q D Hedges Hzn Ho Hon HD Hq) as He.
  intro HDz. apply (ean_exponent_nonzero M classic HM q D He).
  exact (proj2 (er_zero_proper M A D z (proj1 (erb_order_zero M Base D z Hz) HDz)) Hz).
Qed.

End Numerals.

Print Assumptions eaa_set_successor_bounded.
Print Assumptions eaa_numeral_below_trace.
Print Assumptions eaa_numeral_below_tower.
Print Assumptions eaa_zero_below_tower.
