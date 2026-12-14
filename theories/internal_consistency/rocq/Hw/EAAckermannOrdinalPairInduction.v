(** Bounded synchronized induction on two native ordinal traces whose
    lengths may differ.  The fixed relation is an actual Delta0 formula. *)
From Hw Require Import Syntax Theories EARelationalSemantics EARelationalModelLaws
  EANativeInduction EANativeOrder EANativeFieldSemantics EANativeFields
  EANativeRelationTrace EABoundedReverseInduction EAAckermannNumerals
  EAAckermannOrdinalSemantics EAAckermannOrdinalSynchronization.
Unset Implicit Arguments.

Section PairInduction.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P) (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eao_trace_pair_induction R rho c w n B d v m C :
  delta0b TEA R = true -> eao_trace M c w n B -> eao_trace M d v m C -> er_order M n m ->
  eans_fields M rho R c w d v n ->
  (forall i si x y a b, er_order M i n -> er_successor M i si -> er_order M si n ->
    ean_field M c w si x -> ean_field M c w i y ->
    ean_field M d v si a -> ean_field M d v i b ->
    eaa_set_successor M x y -> eaa_set_successor M a b ->
    enrt_relation M rho R x a -> enrt_relation M rho R y b) ->
  forall i, er_order M i n -> eans_fields M rho R c w d v i.
Proof.
  intros HR (z & sn & Hz & Hsn & Hcap & Hlast & Hhead & Hedges)
    (zz & sm & Hzz & Hsm & Hcap' & Hlast' & Hhead' & Hedges') Hnm Hbase Hstep.
  apply (ean_bounded_reverse_induction M classic HM (eans_fields M rho R c w d v) n).
  - exact (eans_fields_definable M classic HM R rho c w d v HR).
  - exact Hbase.
  - intros i si Hi Hsi Hsin IH y b Hy Hb.
    destruct (Hedges i si Hi Hsi Hsin) as (x & yy & Hx & Hyy & Hfx & Hfy & Hsucc).
    destruct (Hedges' i si (ean_order_transitive M classic HM i n m Hi Hnm) Hsi
      (ean_order_transitive M classic HM si n m Hsin Hnm))
      as (a & bb & Ha & Hbb & Hfa & Hfb & Hsucc').
    apply (proj2 (enrt_relation_proper M HM rho R y yy b bb
      (ean_field_unique M classic HM c w i y yy Hy Hfy)
      (ean_field_unique M classic HM d v i b bb Hb Hfb))).
    exact (Hstep i si x yy a bb Hi Hsi Hsin Hfx Hfy Hfa Hfb Hsucc Hsucc' (IH x a Hfx Hfa)).
Qed.

End PairInduction.
Print Assumptions eao_trace_pair_induction.
