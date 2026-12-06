(** Native ordinal indices agree with equality, order, membership, zero and
    successor.  The arguments compare supplied bounded traces and their
    recoded suffixes, so the indices may be nonstandard EA values. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EANativeModelLaws
  EANativeOrder EANativeAddition EANativeAdditionOrder EANativeDivision EANativeCodingAlgebra
  EANativeFieldSemantics EANativeFields EANativeRecoding EANativeTowerShift
  EAAckermannBits EAAckermannNumerals EAAckermannComprehensionAlgebra
  EAAckermannOrdinalSemantics EAAckermannOrdinalTrace
  EAAckermannOrdinalUniqueness EAAckermannOrdinalSuffix EAAckermannOrdinalOrder.
Unset Implicit Arguments.

Section OrdinalAgreement.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma eao_ordinal_ordered_compare k l a b :
  eao_ordinal M k a -> eao_ordinal M l b -> er_order M k l ->
  er_order M a b /\ (eaa_member M a b <-> ~er_order M l k).
Proof.
  intros Ha (c & w & B & z & Hz & Htrace & Hb) Hkl.
  destruct (ean_add_interval M classic HM k l Hkl) as [d Hkd].
  pose proof (ean_add_commutative M classic HM k d l Hkd) as Hdk.
  destruct (ean_field_total M classic HM c w d) as [x [_ Hx]].
  pose proof (eao_trace_suffix M classic HM c w l B z d k x Hz Htrace Hdk Hx) as Hox.
  assert (Hda : ean_field M c w d a).
  { exact (enc_field_output M classic HM c w d x a
      (eao_ordinal_unique M classic HM k x a Hox Ha) Hx). }
  assert (Hdl : er_order M d l) by exact (ean_add_lower_left M classic HM d k l Hdk).
  assert (Hzl : er_order M z l) by exact (ean_zero_le M classic HM z l Hz).
  assert (Hkz : er_addition M k z k).
  { apply (proj2 (er_add_zero_iff M A Base k z k Hz)), er_eq_refl, A. }
  split.
  - exact (proj1 (eao_trace_field_order M classic HM c w l B z d b a
      Htrace Hzl Hdl Hb Hda) (ean_zero_le M classic HM z d Hz)).
  - rewrite (eao_trace_field_member M classic HM c w l B z d b a Htrace Hzl Hdl Hb Hda),
      (ean_add_order_left M classic HM k d z l k Hkd Hkz). reflexivity.
Qed.

Theorem eao_ordinal_order k l a b : eao_ordinal M k a -> eao_ordinal M l b ->
  (er_order M k l <-> er_order M a b).
Proof.
  intros Ha Hb. split; [intro H; exact (proj1 (eao_ordinal_ordered_compare k l a b Ha Hb H))|].
  intro Hab. apply classic. intro Hkl.
  destruct (ean_order_total M classic HM k l) as [H|Hlk]; [exact (Hkl H)|].
  pose proof (proj2 (proj2 (eao_ordinal_ordered_compare l k b a Hb Ha Hlk)) Hkl) as Hmem.
  destruct (er_unary_total M A 0 b) as [sb Hsb].
  apply (ean_successor_strict M classic HM b sb Hsb).
  exact (ean_order_transitive M classic HM sb a b
    (eaa_member_successor_bound M classic HM b sb a Hsb Hmem) Hab).
Qed.

Theorem eao_ordinal_equal k l a b : eao_ordinal M k a -> eao_ordinal M l b ->
  (er_equality M k l <-> er_equality M a b).
Proof.
  intros Ha Hb. split.
  - intro E. apply (eao_ordinal_unique M classic HM l a b); [|exact Hb].
    exact (proj1 (eao_ordinal_index_proper M classic HM k l a E) Ha).
  - intro E. apply (ean_order_antisymmetric M classic HM k l).
    + apply (proj2 (eao_ordinal_order k l a b Ha Hb)).
      exact (proj2 (er_order_proper M A a b b b E (er_eq_refl M A b))
        (ean_order_reflexive M classic HM b)).
    + apply (proj2 (eao_ordinal_order l k b a Hb Ha)).
      exact (proj2 (er_order_proper M A b b a b (er_eq_refl M A b) E)
        (ean_order_reflexive M classic HM b)).
Qed.

Theorem eao_ordinal_member k l a b : eao_ordinal M k a -> eao_ordinal M l b ->
  (eaa_member M a b <-> ~er_order M l k).
Proof.
  intros Ha Hb. split.
  - intros Hmem Hlk. destruct (er_unary_total M A 0 a) as [sa Hsa].
    apply (ean_successor_strict M classic HM a sa Hsa).
    exact (ean_order_transitive M classic HM sa b a
      (eaa_member_successor_bound M classic HM a sa b Hsa Hmem)
      (proj1 (eao_ordinal_order l k b a Hb Ha) Hlk)).
  - intro Hlk. destruct (ean_order_total M classic HM k l) as [Hkl|H]; [|contradiction].
    exact (proj2 (proj2 (eao_ordinal_ordered_compare k l a b Ha Hb Hkl)) Hlk).
Qed.

Theorem eao_zero_ordinal z : er_zero M z -> eao_ordinal M z z.
Proof.
  intro Hz. exists z,z,z,z. split; [exact Hz|].
  split; [exact (eao_trace_zero M classic HM z z Hz)|].
  exact (ean_field_small M classic HM z z z Hz (ean_zero_fits M classic HM z z Hz)).
Qed.

Theorem eao_ordinal_zero_iff k a : eao_ordinal M k a ->
  (er_zero M k <-> er_zero M a).
Proof.
  intro Ha. split; [intro H; exact (eao_ordinal_zero M classic HM k a H Ha)|].
  intro Hza. destruct (er_zero_total M A) as [z Hz].
  assert (E : er_equality M k z).
  { apply (proj2 (eao_ordinal_equal k z a z Ha (eao_zero_ordinal z Hz))).
    exact (er_zero_unique M A a z Hza Hz). }
  exact (proj2 (er_zero_proper M A k z E) Hz).
Qed.

Theorem eao_ordinal_downward k l b : eao_ordinal M l b -> er_order M k l ->
  exists a, eao_ordinal M k a /\ er_order M a b.
Proof.
  intros Hb Hkl. destruct Hb as (c & w & B & z & Hz & Htrace & Hhead).
  destruct (ean_add_interval M classic HM k l Hkl) as [d Hkd].
  destruct (ean_field_total M classic HM c w d) as [a [_ Ha]].
  assert (Hord : eao_ordinal M k a).
  { exact (eao_trace_suffix M classic HM c w l B z d k a Hz Htrace
      (ean_add_commutative M classic HM k d l Hkd) Ha). }
  exists a. split; [exact Hord|].
  assert (Hb : eao_ordinal M l b) by (exists c,w,B,z; auto).
  exact (proj1 (eao_ordinal_order k l a b Hord Hb) Hkl).
Qed.

Lemma eao_set_successor_proper a a' b b' : er_equality M a a' -> er_equality M b b' ->
  (eaa_set_successor M a b <-> eaa_set_successor M a' b').
Proof.
  intros Ea Eb. assert (H : forall x,
    (er_equality M x a \/ eaa_member M x a) <->
    (er_equality M x a' \/ eaa_member M x a')).
  { intro x. rewrite (eaa_member_proper M classic HM x x a a' (er_eq_refl M A x) Ea).
    split; intros [E|H]; [left|now right|left|now right].
    - exact (er_eq_trans M A x a a' E Ea).
    - exact (er_eq_trans M A x a' a E (er_eq_sym M A a a' Ea)). }
  unfold eaa_set_successor. setoid_rewrite H.
  setoid_rewrite (fun x => eaa_member_proper M classic HM x x b b' (er_eq_refl M A x) Eb).
  reflexivity.
Qed.

Theorem eao_ordinal_successor_forward k l a b : er_successor M k l ->
  eao_ordinal M k a -> eao_ordinal M l b -> eaa_set_successor M a b.
Proof.
  intros Hkl Ha (c & w & B & z & Hz & Htrace & Hb).
  destruct (er_unary_total M A 0 z) as [o Ho].
  assert (Hok : er_addition M o k l).
  { apply (proj2 (eaa_add_shift M classic HM z o k l l Ho Hkl)).
    apply (proj2 (eaa_add_zero_left M classic HM z l l Hz)), er_eq_refl, A. }
  destruct Htrace as (zz & sl & Hzz & Hsl & Hcap & Hlast & Hhead & Hedges).
  assert (Htrace : eao_trace M c w l B).
  { exists zz,sl. exact (conj Hzz (conj Hsl (conj Hcap (conj Hlast (conj Hhead Hedges))))). }
  destruct (Hedges z o (ean_zero_le M classic HM z l Hz) Ho
    (ean_add_lower_left M classic HM o k l Hok)) as (u & v & Hu & Hv & Hfu & Hfv & Hsucc).
  assert (Huord : eao_ordinal M k u).
  { exact (eao_trace_suffix M classic HM c w l B z o k u Hz Htrace Hok Hfu). }
  exact (proj1 (eao_set_successor_proper u a v b
    (eao_ordinal_unique M classic HM k u a Huord Ha)
    (ean_field_unique M classic HM c w z v b Hfv Hb)) Hsucc).
Qed.

Theorem eao_ordinal_successor k l a b : eao_ordinal M k a -> eao_ordinal M l b ->
  (er_successor M k l <-> eaa_set_successor M a b).
Proof.
  intros Ha Hb. split; [intro H; exact (eao_ordinal_successor_forward k l a b H Ha Hb)|].
  intro Hsucc. assert (Hlk : ~er_order M l k).
  { apply (proj1 (eao_ordinal_member k l a b Ha Hb)), (eaa_set_successor_member M HM a b Hsucc). }
  destruct (er_unary_total M A 0 k) as [sk Hsk].
  assert (Hskl : er_order M sk l).
  { destruct (ean_order_total M classic HM k l) as [Hkl|H]; [|contradiction].
    destruct (ean_order_discrete M classic HM k l sk Hsk Hkl) as [E|H]; [|exact H].
    exfalso. apply Hlk. exact (proj2 (er_order_proper M A l l k l
      (er_eq_refl M A l) E) (ean_order_reflexive M classic HM l)). }
  destruct (eao_ordinal_downward sk l b Hb Hskl) as (d & Hd & Hdb).
  assert (Ebd : er_equality M b d).
  { exact (eao_set_successor_unique M classic HM a a b d (er_eq_refl M A a) Hsucc
      (eao_ordinal_successor_forward k sk a d Hsk Ha Hd)). }
  assert (Els : er_equality M l sk).
  { exact (proj2 (eao_ordinal_equal l sk b d Hb Hd) Ebd). }
  exact (proj2 (er_unary_proper M A 0 k k l sk (er_eq_refl M A k) Els) Hsk).
Qed.

End OrdinalAgreement.

Print Assumptions eao_ordinal_order.
Print Assumptions eao_ordinal_equal.
Print Assumptions eao_ordinal_member.
Print Assumptions eao_ordinal_zero_iff.
Print Assumptions eao_ordinal_successor.
