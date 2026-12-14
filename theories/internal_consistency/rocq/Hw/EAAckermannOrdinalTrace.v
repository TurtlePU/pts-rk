(** Uniform ordinal traces at arbitrary, possibly nonstandard, EA indices.
    A source tower supplies bounds; original formula-indexed Delta0 induction
    constructs the trace.  No recursion on an external natural number is used. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EARelationalRecurrences EANativeInduction EANativeModelLaws EANativeOrder
  EANativePredecessor EANativeCodingSyntax EANativeCodingAlgebra EANativeFieldSemantics EANativeFields
  EANativeRecodingSemantics EANativeRecoding EANativeTowerSemantics EANativeTower
  EAAckermannNumerals EAAckermannComprehensionAlgebra
  EAAckermannOrdinalSemantics EAAckermannOrdinalDefinability.
Unset Implicit Arguments.

Definition eao_ordinal M k a := exists d w B z,
  er_zero M z /\ eao_trace M d w k B /\ ean_field M d w z a.

Section OrdinalTrace.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.
Let Base := ean_model_base_laws M classic HM.

Lemma eao_value_fits b B : er_order M b B -> enc_exp_fits M b B.
Proof.
  intros Hb e He Heb. apply (ent_exp_fits_self M classic HM B e He).
  exact (ean_order_transitive M classic HM e b B Heb Hb).
Qed.

Theorem eao_trace_zero B z : er_zero M z -> eao_trace M z B z B.
Proof.
  intro Hz. destruct (er_unary_total M A 0 z) as [o Ho].
  pose proof (ean_zero_fits M classic HM z B Hz) as Hfit.
  pose proof (ean_field_small M classic HM z B z Hz Hfit) as Hfield.
  exists z,o. split; [exact Hz|]. split; [exact Ho|]. split.
  - exact (ean_sequence_bound_single M classic HM z B z o Hz Ho Hfit).
  - split; [exact Hfield|]. split.
    + exists z. split; [exact (ean_zero_le M classic HM z B Hz)|exact Hfield].
    + intros i si Hi Hsi Hsiz. exfalso. apply (ean_successor_strict M classic HM i si Hsi).
      exact (ean_order_transitive M classic HM si z i Hsiz (ean_zero_le M classic HM z i Hz)).
Qed.

Theorem eao_trace_prepend d B k sk z a b e :
  er_successor M k sk -> er_zero M z -> eao_trace M d B k B ->
  ean_field M d B z a -> er_order M a B -> er_order M b B ->
  eaa_set_successor M a b -> ean_prepend M d B b e -> eao_trace M e B sk B.
Proof.
  intros Hsk Hz [zz [s [Hzz [Hs [Hseq [Hinit [Hhead Hedges]]]]]]]
    Hda Ha Hb Hsucc He.
  pose proof (eao_value_fits b B Hb) as Hfit.
  destruct (er_unary_total M A 0 sk) as [ssk Hssk].
  exists zz,ssk. split; [exact Hzz|]. split; [exact Hssk|]. split.
  - apply (ean_prepend_bound M classic HM d B b e sk ssk Hssk); [|exact Hfit|exact He].
    exact (proj1 (ean_sequence_bound_proper M A d d B B s sk
      (er_eq_refl M A d) (er_eq_refl M A B) (er_unary_unique M A 0 k s sk Hs Hsk)) Hseq).
  - split.
    + exact (ean_prepend_field M classic HM d B b e k sk zz Hsk Hfit He Hinit).
    + split.
      * exists b. split; [exact Hb|]. exact (ean_prepend_first M classic HM d B b e zz Hzz Hfit He).
      * intros i si Hi Hsi Hsisk.
        destruct (ean_predecessor_cases M classic HM i) as [Hiz|[j [_ Hji]]].
        -- exists a,b. split; [exact Ha|]. split; [exact Hb|]. split.
           ++ apply (ean_prepend_field M classic HM d B b e i si a Hsi Hfit He).
              exact (enc_field_index M classic HM d B z i a (er_zero_unique M A z i Hz Hiz) Hda).
           ++ split; [exact (ean_prepend_first M classic HM d B b e i Hiz Hfit He)|exact Hsucc].
        -- assert (Hik : er_order M i k).
           { exact (proj2 (ean_successor_order M classic HM i k si sk Hsi Hsk) Hsisk). }
           assert (Hjk : er_order M j k).
           { exact (ean_order_transitive M classic HM j i k (ean_successor_le M classic HM j i Hji) Hik). }
           destruct (Hedges j i Hjk Hji Hik) as [u [v [Hu [Hv [Hfu [Hfv Huv]]]]]].
           exists u,v. split; [exact Hu|]. split; [exact Hv|]. split.
           ++ exact (ean_prepend_field M classic HM d B b e i si u Hsi Hfit He Hfu).
           ++ split; [|exact Huv]. exact (ean_prepend_field M classic HM d B b e j i v Hji Hfit He Hfv).
Qed.

Lemma eao_sum_lt_left i k n : eao_sum_lt M i k n -> er_order M i n.
Proof.
  intros [v [Hv Hnv]]. apply (ean_order_transitive M classic HM i v n).
  - exact (ean_add_lower_left M classic HM i k v Hv).
  - destruct (ean_order_total M classic HM v n); assumption || contradiction.
Qed.

Lemma eao_sum_lt_shift i si k sk n : er_successor M i si -> er_successor M k sk ->
  eao_sum_lt M i sk n -> eao_sum_lt M si k n.
Proof.
  intros Hsi Hsk [v [Hv Hnv]]. exists v. split; [|exact Hnv].
  exact (proj2 (eaa_add_shift M classic HM i si k sk v Hsi Hsk) Hv).
Qed.

Lemma eao_stage_zero c w n B z : ent_tower_edges M c w n B -> er_zero M z ->
  eao_stage M c w n B z.
Proof.
  intros Hedges Hz i t Hin Ht [v [Hv Hnv]] Hfield.
  assert (Hni : ~er_order M n i).
  { intro Hni. apply Hnv. exact (proj2 (er_order_proper M A n n v i
      (er_eq_refl M A n) (proj1 (er_add_zero_iff M A Base i z v Hz) Hv)) Hni). }
  destruct (er_unary_total M A 0 i) as [si Hsi].
  assert (Hsin : er_order M si n).
  { destruct (ean_order_discrete M classic HM i n si Hsi Hin) as [Ei|H]; [|exact H].
    exfalso. apply Hni. exact (proj2 (er_order_proper M A n n i n
      (er_eq_refl M A n) Ei) (ean_order_reflexive M classic HM n)). }
  destruct (Hedges i si Hin Hsi Hsin) as [q [r [_ [_ [Hq [Hr Hexp]]]]]].
  assert (Hexp' : er_exponent M q t).
  { exact (proj1 (er_unary_proper M A 1 q q r t (er_eq_refl M A q)
      (ean_field_unique M classic HM c w i r t Hr Hfield)) Hexp). }
  exists z. split; [exact (eao_trace_zero B z Hz)|]. exists z,z.
  split; [exact Hz|]. split; [exact (ean_zero_le M classic HM z B Hz)|]. split.
  - exact (ean_field_small M classic HM z B z Hz (ean_zero_fits M classic HM z B Hz)).
  - intro Htz. apply (ean_exponent_nonzero M classic HM q t Hexp').
    exact (proj2 (er_zero_proper M A t z (proj1 (erb_order_zero M Base t z Hz) Htz)) Hz).
Qed.

Lemma eao_stage_step c w n B k sk : ent_tower_edges M c w n B ->
  er_successor M k sk -> eao_stage M c w n B k -> eao_stage M c w n B sk.
Proof.
  intros Hedges Hsk IH i t Hin Ht Hsum Hfield.
  destruct (er_unary_total M A 0 i) as [si Hsi].
  pose proof (eao_sum_lt_shift i si k sk n Hsi Hsk Hsum) as Hsum'.
  pose proof (eao_sum_lt_left si k n Hsum') as Hsin.
  destruct (Hedges i si Hin Hsi Hsin) as [q [r [HqB [HrB [Hq [Hr Hexp]]]]]].
  assert (Hexp' : er_exponent M q t).
  { exact (proj1 (er_unary_proper M A 1 q q r t (er_eq_refl M A q)
      (ean_field_unique M classic HM c w i r t Hr Hfield)) Hexp). }
  destruct (IH si q Hsin HqB Hsum' Hq) as [d [Htrace [z [a [Hz [Ha [Hda Hqa]]]]]]].
  destruct (eaa_set_successor_bounded M classic HM a q t Hqa Hexp') as [b [Htb Hsucc]].
  assert (Hb : er_order M b B).
  { apply (ean_order_transitive M classic HM b t B); [|exact Ht].
    destruct (ean_order_total M classic HM b t); assumption || contradiction. }
  destruct (ean_prepend_total M HM d B b) as [e He]. exists e. split.
  - exact (eao_trace_prepend d B k sk z a b e Hsk Hz Htrace Hda Ha Hb Hsucc He).
  - exists z,b. split; [exact Hz|]. split; [exact Hb|]. split; [|exact Htb].
    exact (ean_prepend_first M classic HM d B b e z Hz (eao_value_fits b B Hb) He).
Qed.

Theorem eao_stage_total c w n B : ent_tower_edges M c w n B ->
  forall k, eao_stage M c w n B k.
Proof.
  intro Hedges. apply (ean_definable_induction M classic HM (eao_stage M c w n B)).
  - exact (eao_stage_bounded_definable M classic HM c w n B).
  - intros z Hz. exact (eao_stage_zero c w n B z Hedges Hz).
  - intros k sk Hsk IH. exact (eao_stage_step c w n B k sk Hedges Hsk IH).
Qed.

Theorem eao_uniform_trace c w n B z D k : er_zero M z ->
  ean_field M c w z D -> ent_tower_trace M c w n B -> ~er_order M n k ->
  exists d a, eao_trace M d B k B /\ er_order M a B /\ ean_field M d B z a /\ ~er_order M D a.
Proof.
  intros Hz HD [zz [sn [Hzz [Hsn [Hcap [Hinit [[r [Hr Hhead]] Hedges]]]]]]] Hnk.
  assert (HDB : er_order M D B).
  { apply (proj1 (er_order_proper M A r D B B
      (ean_field_unique M classic HM c w z r D
        (enc_field_index M classic HM c w zz z r (er_zero_unique M A zz z Hzz Hz) Hhead) HD)
      (er_eq_refl M A B))), Hr. }
  assert (Hsum : eao_sum_lt M z k n).
  { exists k. split; [|exact Hnk]. exact (proj2 (eaa_add_zero_left M classic HM z k k Hz)
      (er_eq_refl M A k)). }
  destruct (eao_stage_total c w n B Hedges k z D
    (ean_zero_le M classic HM z n Hz) HDB Hsum HD)
    as [d [Htrace [z' [a [Hz' [Ha [Hda Hlt]]]]]]].
  exists d,a. split; [exact Htrace|]. split; [exact Ha|]. split; [|exact Hlt].
  exact (enc_field_index M classic HM d B z' z a (er_zero_unique M A z' z Hz' Hz) Hda).
Qed.

Theorem eao_ordinal_below_tower c w n B z D k : er_zero M z ->
  ean_field M c w z D -> ent_tower_trace M c w n B -> ~er_order M n k ->
  exists a, ~er_order M D a /\ eao_ordinal M k a.
Proof.
  intros Hz HD Htrace Hnk.
  destruct (eao_uniform_trace c w n B z D k Hz HD Htrace Hnk)
    as [d [a [Ht [Ha [Hfield Hlt]]]]].
  exists a. split; [exact Hlt|]. exists d,B,B,z. auto.
Qed.

Theorem eao_ordinal_on_cut k : ent_superexp M k -> exists a, eao_ordinal M k a.
Proof.
  intros [v Hv]. destruct (er_unary_total M A 0 k) as [sk Hsk],
    (er_unary_total M A 1 v) as [ev Hev].
  destruct (ent_bounded_tower_successor M classic HM k sk v ev Hsk Hev Hv)
    as [c [Ht [z [Hz Hhead]]]].
  destruct (eao_ordinal_below_tower c ev sk ev z ev k Hz Hhead Ht
    (ean_successor_strict M classic HM k sk Hsk)) as [a [_ Ha]]. now exists a.
Qed.

End OrdinalTrace.

Print Assumptions eao_trace_prepend.
Print Assumptions eao_stage_total.
Print Assumptions eao_uniform_trace.
Print Assumptions eao_ordinal_below_tower.
Print Assumptions eao_ordinal_on_cut.
