(** A single bounded recoder for arbitrary, including nonstandard, EA models. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder
  EANativePredecessor EANativeCodingSyntax EANativeFieldSemantics
  EANativeFields EANativeRecodingSemantics.
Unset Implicit Arguments.

Section Recoding.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Lemma enc_field_index c w i j r : er_equality M i j ->
  ean_field M c w i r -> ean_field M c w j r.
Proof.
  intros E H. exact (proj1 (ean_field_proper M classic A c c w w i j r r
    (er_eq_refl M A c) (er_eq_refl M A w) E (er_eq_refl M A r)) H).
Qed.

Lemma enc_field_output c w i r s : er_equality M r s ->
  ean_field M c w i r -> ean_field M c w i s.
Proof.
  intros E H. exact (proj1 (ean_field_proper M classic A c c w w i i r s
    (er_eq_refl M A c) (er_eq_refl M A w) (er_eq_refl M A i) E) H).
Qed.

Lemma enc_fits_at c w n v i r : enc_fits M c w n v -> er_order M i n ->
  ean_field M c w i r -> enc_exp_fits M r v.
Proof.
  intros H Hi Hr. exact (H i Hi r (ean_field_bound M classic HM c w i r Hr) Hr).
Qed.

Lemma enc_same_at c w d v n i r : enc_same M c w d v n -> er_order M i n ->
  ean_field M c w i r -> ean_field M d v i r.
Proof.
  intros H Hi Hr. exact (H i Hi r (ean_field_bound M classic HM c w i r Hr) Hr).
Qed.

Lemma enc_fits_shift c w n sn v q : er_successor M n sn ->
  enc_fits M c w sn v -> ean_shift M c w q -> enc_fits M q w n v.
Proof.
  intros Hsn Hfit Hq i Hi r _ Hr.
  destruct (er_unary_total M A 0 i) as [si Hsi].
  apply (enc_fits_at c w sn v si r Hfit).
  - exact (proj1 (ean_successor_order M classic HM i n si sn Hsi Hsn) Hi).
  - exact (ean_shift_field M classic HM c w q i si r Hsi Hq Hr).
Qed.

Lemma enc_same_base c w v z r : er_zero M z -> ean_field M c w z r ->
  enc_exp_fits M r v -> enc_same M c w r v z.
Proof.
  intros Hz Hr Hfit i Hi s _ Hs.
  pose proof (proj1 (erb_order_zero M (ean_model_base_laws M classic HM) i z Hz) Hi) as Ei.
  pose proof (enc_field_index c w i z s Ei Hs) as Hs0.
  pose proof (ean_field_unique M classic HM c w z r s Hr Hs0) as Er.
  apply (enc_field_index r v z i s (er_eq_sym M A i z Ei)).
  apply (enc_field_output r v z r s Er).
  exact (ean_field_small M classic HM r v z Hz Hfit).
Qed.

Lemma enc_same_extend c w q d v e r n sn z : er_successor M n sn -> er_zero M z ->
  ean_shift M c w q -> ean_field M c w z r -> enc_same M q w d v n ->
  enc_exp_fits M r v -> ean_prepend M d v r e -> enc_same M c w e v sn.
Proof.
  intros Hsn Hz Hq Hr Hd Hfit He i Hi s _ Hs.
  destruct (ean_predecessor_cases M classic HM i) as [Hzi|[j [_ Hji]]].
  - pose proof (er_zero_unique M A i z Hzi Hz) as Ei.
    pose proof (enc_field_index c w i z s Ei Hs) as Hs0.
    pose proof (ean_field_unique M classic HM c w z r s Hr Hs0) as Er.
    apply (enc_field_index e v z i s (er_eq_sym M A i z Ei)).
    apply (enc_field_output e v z r s Er).
    exact (ean_prepend_first M classic HM d v r e z Hz Hfit He).
  - assert (Hj : er_order M j n).
    { exact (proj2 (ean_successor_order M classic HM j n i sn Hji Hsn) Hi). }
    apply (ean_prepend_field M classic HM d v r e j i s Hji Hfit He).
    apply (enc_same_at q w d v n j s Hd Hj).
    exact (proj2 (ean_shift_field_iff M classic HM c w q j i s Hji Hq) Hs).
Qed.

Lemma enc_recode_zero C w v z : er_zero M z -> enc_recode_property M C w v z.
Proof.
  intros Hz c Hc Hfit.
  destruct (ean_field_total M classic HM c w z) as [r [Hrc Hr]],
    (er_unary_total M A 0 z) as [o Ho].
  assert (Hrv : enc_exp_fits M r v).
  { exact (enc_fits_at c w z v z r Hfit (ean_order_reflexive M classic HM z) Hr). }
  exists r. split.
  - exists o. split; [exact Ho|].
    exact (ean_sequence_bound_single M classic HM r v z o Hz Ho Hrv).
  - exact (enc_same_base c w v z r Hz Hr Hrv).
Qed.

Lemma enc_recode_step C w v n sn : er_successor M n sn ->
  enc_recode_property M C w v n -> enc_recode_property M C w v sn.
Proof.
  intros Hsn IH c Hc Hfit.
  destruct (ean_shift_total M classic HM c w) as [q [Hqc Hq]].
  destruct (IH q (ean_order_transitive M classic HM q c C Hqc Hc)
    (enc_fits_shift c w n sn v q Hsn Hfit Hq)) as [d Hd].
  destruct (er_zero_total M A) as [z Hz].
  destruct (ean_field_total M classic HM c w z) as [r [Hrc Hr]].
  assert (Hrv : enc_exp_fits M r v).
  { exact (enc_fits_at c w sn v z r Hfit (ean_zero_le M classic HM z sn Hz) Hr). }
  destruct (ean_prepend_total M HM d v r) as [e He],
    (er_unary_total M A 0 sn) as [ssn Hssn].
  exists e. split.
  - exists ssn. split; [exact Hssn|].
    apply (ean_prepend_bound M classic HM d v r e sn ssn Hssn).
    + exact (enc_recoded_length_bound M A q w d v n sn Hsn Hd).
    + exact Hrv.
    + exact He.
  - exact (enc_same_extend c w q d v e r n sn z Hsn Hz Hq Hr (proj2 Hd) Hrv He).
Qed.

Theorem enc_recode_total c w v n : enc_fits M c w n v ->
  exists d, enc_recoded M c w d v n.
Proof.
  assert (H : forall k, enc_recode_property M c w v k).
  { apply (ean_definable_induction M classic HM (enc_recode_property M c w v)).
    - exact (enc_recode_bounded_definable M classic HM c w v).
    - exact (enc_recode_zero c w v).
    - exact (enc_recode_step c w v). }
  exact (H n c (ean_order_reflexive M classic HM c)).
Qed.

End Recoding.

Print Assumptions enc_fits_shift.
Print Assumptions enc_same_base.
Print Assumptions enc_recode_total.
