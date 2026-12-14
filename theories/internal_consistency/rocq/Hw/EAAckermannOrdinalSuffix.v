(** Native suffixes of ordinal traces.  Recoding supplies the exact array
    capacity of each suffix, even when its shifted source has no useful
    capacity certificate.  All indices are values of the original EA model. *)
From Hw Require Import Syntax Theories EARelationalSemantics
  EARelationalModelLaws EARelationalRecurrences EANativeModelLaws
  EANativeOrder EANativeAddition EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecoding EANativeTowerShift
  EAAckermannNumerals EAAckermannComprehensionAlgebra EAAckermannOrdinalSemantics EAAckermannOrdinalTrace.
Unset Implicit Arguments.

Section OrdinalSuffix.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma eao_edges_field_bound c w n B z : er_zero M z ->
  ean_field M c w n z -> eao_edges M c w n B ->
  forall i x, er_order M i n -> ean_field M c w i x -> er_order M x B.
Proof.
  intros Hz Hlast Hedges i x Hin Hx.
  destruct (er_unary_total M A 0 i) as [si Hsi].
  destruct (ean_order_discrete M classic HM i n si Hsi Hin) as [E|Hsin].
  - assert (Ex : er_equality M x z).
    { apply (ean_field_unique M classic HM c w n x z); [|exact Hlast].
      exact (enc_field_index M classic HM c w i n x E Hx). }
    exact (proj2 (er_order_proper M A x z B B Ex (er_eq_refl M A B))
      (ean_zero_le M classic HM z B Hz)).
  - destruct (Hedges i si Hin Hsi Hsin) as (u & v & Hu & Hv & Hfu & Hfv & Huv).
    exact (proj2 (er_order_proper M A x v B B
      (ean_field_unique M classic HM c w i x v Hx Hfv) (er_eq_refl M A B)) Hv).
Qed.

Theorem eao_raw_trace_recode c w n B z r : er_zero M z ->
  ean_field M c w n z -> ean_field M c w z r -> eao_edges M c w n B ->
  exists d, eao_trace M d B n B /\ ean_field M d B z r.
Proof.
  intros Hz Hlast Hhead Hedges.
  pose proof (eao_edges_field_bound c w n B z Hz Hlast Hedges) as Hbound.
  assert (Hfit : enc_fits M c w n B).
  { intros i Hi x _ Hx. exact (eao_value_fits M classic HM x B (Hbound i x Hi Hx)). }
  destruct (enc_recode_total M classic HM c w B n Hfit) as [d Hd].
  destruct (er_unary_total M A 0 n) as [sn Hsn].
  assert (Hsame : forall i x, er_order M i n ->
      ean_field M c w i x -> ean_field M d B i x).
  { intros i x Hi Hx. exact (enc_same_at M classic HM c w d B n i x
      (proj2 Hd) Hi Hx). }
  assert (Hhead' : ean_field M d B z r).
  { exact (Hsame z r (ean_zero_le M classic HM z n Hz) Hhead). }
  exists d. split; [|exact Hhead']. exists z,sn.
  split; [exact Hz|]. split; [exact Hsn|].
  split; [exact (enc_recoded_length_bound M A c w d B n sn Hsn Hd)|].
  split; [exact (Hsame n z (ean_order_reflexive M classic HM n) Hlast)|].
  split.
  - exists r. split; [exact (Hbound z r (ean_zero_le M classic HM z n Hz) Hhead)|exact Hhead'].
  - intros i si Hi Hsi Hsin.
    destruct (Hedges i si Hi Hsi Hsin) as (x & y & Hx & Hy & Hfx & Hfy & Hsucc).
    exists x,y. split; [exact Hx|]. split; [exact Hy|].
    split; [exact (Hsame si x Hsin Hfx)|].
    split; [exact (Hsame i y Hi Hfy)|exact Hsucc].
Qed.

Theorem eao_shift_edges c w n B k a wk q : er_addition M k a n ->
  er_multiplication M w k wk -> ean_shift M c wk q ->
  eao_edges M c w n B -> eao_edges M q w a B.
Proof.
  intros Hka Hwk Hq Hedges i si Hi Hsi Hsia.
  destruct (er_binary_total M A 0 k i) as [ki Hki],
    (er_binary_total M A 0 k si) as [ksi Hksi].
  assert (Hkis : er_successor M ki ksi).
  { exact (proj1 (er_add_successor_iff M A (ean_model_base_laws M classic HM)
      k i si ki ksi Hsi Hki) Hksi). }
  destruct (Hedges ki ksi
    (proj2 (ean_add_order_left M classic HM k i a ki n Hki Hka) Hi) Hkis
    (proj2 (ean_add_order_left M classic HM k si a ksi n Hksi Hka) Hsia))
    as (x & y & Hx & Hy & Hfx & Hfy & Hsucc).
  exists x,y. split; [exact Hx|]. split; [exact Hy|]. split.
  - exact (proj2 (ean_shift_field_add M classic HM c w k wk q si ksi x Hwk Hksi Hq) Hfx).
  - split; [|exact Hsucc].
    exact (proj2 (ean_shift_field_add M classic HM c w k wk q i ki y Hwk Hki Hq) Hfy).
Qed.

Theorem eao_trace_suffix c w n B z k a r : er_zero M z ->
  eao_trace M c w n B -> er_addition M k a n ->
  ean_field M c w k r -> eao_ordinal M a r.
Proof.
  intros Hz (zz & sn & Hzz & Hsn & Hcap & Hlast & Hhead & Hedges) Hka Hr.
  destruct (er_binary_total M A 1 w k) as [wk Hwk].
  destruct (ean_shift_total M classic HM c wk) as [q [_ Hq]].
  assert (Hlast' : ean_field M q w a z).
  { apply (proj2 (ean_shift_field_add M classic HM c w k wk q a n z Hwk Hka Hq)).
    exact (enc_field_output M classic HM c w n zz z (er_zero_unique M A zz z Hzz Hz) Hlast). }
  assert (Hkz : er_addition M k z k).
  { apply (proj2 (er_add_zero_iff M A (ean_model_base_laws M classic HM) k z k Hz)), er_eq_refl, A. }
  assert (Hhead' : ean_field M q w z r).
  { exact (proj2 (ean_shift_field_add M classic HM c w k wk q z k r Hwk Hkz Hq) Hr). }
  destruct (eao_raw_trace_recode q w a B z r Hz Hlast' Hhead'
    (eao_shift_edges c w n B k a wk q Hka Hwk Hq Hedges)) as (d & Hd & Hdr).
  exists d,B,B,z. auto.
Qed.

Theorem eao_ordinal_value_proper k a b : er_equality M a b ->
  (eao_ordinal M k a <-> eao_ordinal M k b).
Proof.
  assert (H : forall a b, er_equality M a b -> eao_ordinal M k a -> eao_ordinal M k b).
  { intros x y E (c & w & B & z & Hz & Htrace & Hhead).
    exists c,w,B,z. split; [exact Hz|]. split; [exact Htrace|].
    exact (enc_field_output M classic HM c w z x y E Hhead). }
  intro E. split; [exact (H a b E)|exact (H b a (er_eq_sym M A a b E))].
Qed.

Theorem eao_ordinal_index_proper k l a : er_equality M k l ->
  (eao_ordinal M k a <-> eao_ordinal M l a).
Proof.
  assert (H : forall k l, er_equality M k l -> eao_ordinal M k a -> eao_ordinal M l a).
  { intros u v E (c & w & B & z & Hz & Htrace & Hhead).
    apply (eao_trace_suffix c w u B z z v a Hz Htrace); [|exact Hhead].
    exact (proj2 (eaa_add_zero_left M classic HM z v u Hz) E). }
  intro E. split; [exact (H k l E)|exact (H l k (er_eq_sym M A k l E))].
Qed.

End OrdinalSuffix.

Print Assumptions eao_edges_field_bound.
Print Assumptions eao_raw_trace_recode.
Print Assumptions eao_trace_suffix.
Print Assumptions eao_ordinal_index_proper.
